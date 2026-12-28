-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Parseval on a cube at the two normalizations used in section 6.
module
public import Packing.Core
public import Packing.Filler.Fourier
public import Packing.Product.Lifting

@[expose] public noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate
namespace Packing.PeriodicField
open Filler

variable {d : ℕ} {R : ℝ} {f g : X d → ℂ}

def mode (R : ℝ) (l : Lattice d) (x : X d) : ℂ :=
  wave (-⟪frequency R l, x⟫_ℝ)

/-- Unnormalized coefficient, with the function extended by zero off the cube. -/
def moment (R : ℝ) (f : X d → ℂ) (l : Lattice d) := ∫ x, mode R l x * f x

/-- Field coefficients include the inverse period volume. -/
def average (R : ℝ) (f : X d → ℂ) (l : Lattice d) :=
  ((R ^ d : ℝ) : ℂ)⁻¹ * moment R f l

section Chart
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

private def point (R : ℝ) (θ : Product.Torus d) : X d :=
  R • WithLp.toLp 2 (Product.unitCoord θ)

private theorem point_integral {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hR : 0 < R) {v : X d → E} (hs : Function.support v ⊆ cube d R) :
    (∫ θ : Product.Torus d, v (point R θ)) = (R ^ d)⁻¹ • ∫ x, v x := by
  let w : X d → E := fun x => v (R • x)
  have hp := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).symm
  have hw : (∫ y : Fin d → ℝ, w (WithLp.toLp 2 y)) = (R ^ d)⁻¹ • ∫ x, v x := by
    refine (hp.integral_comp' w).trans ?_
    simpa only [finrank_euclideanSpace, Fintype.card_fin] using
      Measure.integral_comp_smul_of_nonneg volume v R (hR := hR.le)
  rw [← hw, UnitAddTorus.integral_preimage _ (fun _ => 0)]
  let S := {y : Fin d → ℝ | ∀ i, y i ∈ Ioc 0 (0 + 1)}
  have hzero (y : Fin d → ℝ) (hy : y ∉ S) : w (WithLp.toLp 2 y) = 0 := by
    by_contra h
    have hh : R • (WithLp.toLp 2 y : X d) ∈ cube d R := hs h
    apply hy
    intro i
    have hi : 0 < R * y i ∧ R * y i < R := hh i
    exact ⟨pos_of_mul_pos_right hi.1 hR.le, (lt_of_mul_lt_mul_left
      (show R * y i < R * (0 + 1) by simpa using hi.2) hR.le).le⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
  apply setIntegral_congr_fun (MeasurableSet.univ_pi' (fun _ => measurableSet_Ioc))
  intro y hy
  have he : Product.unitCoord (fun i => y i : Product.Torus d) = y :=
    congrArg Subtype.val
      ((UnitAddTorus.measurableEquivPiIoc (fun _ : Fin d => 0)).apply_symm_apply ⟨y, hy⟩)
  simp only [point, he, w]

private theorem point_mem (hR : 0 < R) (hf : MemLp f 2) :
    MemLp (fun θ : Product.Torus d => f (point R θ)) 2 := by
  have hm : MemLp (fun x : X d => f (R • x)) 2 := by
    have ha := hf.aestronglyMeasurable.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_smul (volume : Measure (X d)) hR.ne')
    exact (memLp_two_iff_integrable_sq_norm ha).mpr (hf.norm.integrable_sq.comp_smul hR.ne')
  exact ((hm.comp_measurePreserving (PiLp.volume_preserving_toLp (Fin d))).restrict
    (Product.cell 0)).comp_measurePreserving (Product.cell_preserving d)

private theorem mode_point (hR : 0 < R) (l : Lattice d) (θ : Product.Torus d) :
    mode R l (point R θ) = UnitAddTorus.mFourier (-l) θ := by
  have hθ (i : Fin d) : (Product.unitCoord θ i : UnitAddCircle) = θ i :=
    congrFun ((UnitAddTorus.measurableEquivPiIoc (fun _ : Fin d => 0)).symm_apply_apply θ) i
  simp only [mode, wave, PiLp.inner_apply, Real.inner_apply,
    Complex.ofReal_neg, Complex.ofReal_sum, ← Finset.sum_neg_distrib, Finset.mul_sum,
    Complex.exp_sum, UnitAddTorus.mFourier, ContinuousMap.coe_mk, Pi.neg_apply]
  apply Finset.prod_congr rfl
  intro i _
  rw [← hθ i, AddCircle.fourier_coe_apply]
  congr 1
  simp [frequency, point]
  field_simp

private theorem point_coeff (hR : 0 < R) (hf : MemLp f 2)
    (hs : Function.support f ⊆ cube d R) (l : Lattice d) :
    UnitAddTorus.mFourierCoeff ((point_mem hR hf).toLp _) l = average R f l := by
  have hs' : Function.support (fun x => mode R l x * f x) ⊆ cube d R := by
    intro x hx
    exact hs (right_ne_zero_of_mul hx)
  unfold UnitAddTorus.mFourierCoeff average moment
  rw [← Complex.ofReal_inv, ← Complex.real_smul, ← point_integral hR hs']
  apply integral_congr_ae
  filter_upwards [(point_mem hR hf).coeFn_toLp] with θ hθ
  rw [hθ, mode_point hR, smul_eq_mul]

/-- Parseval pairing with one raw and one averaged coefficient. -/
theorem hasSum_pairing (hR : 0 < R) (hf : MemLp f 2) (hg : MemLp g 2)
    (hs : Function.support f ⊆ cube d R) (ht : Function.support g ⊆ cube d R) :
    HasSum (fun l => conj (moment R f l) * average R g l) (∫ x, conj (f x) * g x) := by
  have hs' : Function.support (fun x => conj (f x) * g x) ⊆ cube d R :=
    fun _ hx => ht (right_ne_zero_of_mul hx)
  have eq : (∫ θ, conj ((point_mem hR hf).toLp _ θ) * (point_mem hR hg).toLp _ θ) =
      (R ^ d)⁻¹ • (∫ x, conj (f x) * g x) := by
    rw [← point_integral hR hs']
    apply integral_congr_ae
    filter_upwards [(point_mem hR hf).coeFn_toLp, (point_mem hR hg).coeFn_toLp]
      with θ hx hy
    rw [hx, hy]
  have h := UnitAddTorus.hasSum_prod_mFourierCoeff (d := Fin d)
    ((point_mem hR hf).toLp _) ((point_mem hR hg).toLp _)
  rw [eq, Complex.real_smul, Complex.ofReal_inv] at h
  have hv : ((R ^ d : ℝ) : ℂ) ≠ 0 := by positivity
  have hh := h.mul_left ((R ^ d : ℝ) : ℂ)
  rw [mul_inv_cancel_left₀ hv] at hh
  refine hh.congr_fun (fun l => ?_)
  rw [point_coeff hR hf hs, point_coeff hR hg ht, average.eq_def R f l, map_mul, map_inv₀,
    Complex.conj_ofReal, ← mul_assoc ((R ^ d : ℝ) : ℂ), mul_inv_cancel_left₀ hv]

theorem hasSum_energy (hR : 0 < R) (hf : MemLp f 2)
    (hs : Function.support f ⊆ cube d R) :
    HasSum (fun l => ‖average R f l‖ ^ 2) ((R ^ d)⁻¹ * ∫ x, ‖f x‖ ^ 2) := by
  have hs' : Function.support (fun x => ‖f x‖ ^ 2) ⊆ cube d R := by
    intro x hx
    apply hs
    intro h
    exact hx (by simp [h])
  have h := UnitAddTorus.hasSum_sq_mFourierCoeff (d := Fin d) ((point_mem hR hf).toLp _)
  simp_rw [point_coeff hR hf hs] at h
  rw [← smul_eq_mul, ← point_integral hR hs']
  convert h using 1
  apply integral_congr_ae
  filter_upwards [(point_mem hR hf).coeFn_toLp] with θ hθ
  rw [hθ]

end Chart
end Packing.PeriodicField
