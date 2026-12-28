-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Identify the two terms in the lifted Fourier coefficient on almost every fiber.
module
public import Packing.Core
public import Packing.FiberChord.Test

@[expose] public noncomputable section
open MeasureTheory Set Filter
open scoped RealInnerProductSpace ContDiff
namespace Packing.FiberChord
open Packing.Product
variable {n r m : ℕ} {P : Drum n r} {C : ℝ}

local instance coeffMeasure : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance coeffProb : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- The equality defining a representative can be pulled back in both variables. -/
theorem pull_ae (P : Drum n r) {p : X (n+r) → Prop} (hp : ∀ᵐ z, p z) :
    ∀ᵐ x ∂volume.restrict P.base, ∀ᵐ y ∂volume.restrict (cell (0 : Lattice r)),
      p (P.pull x y) := by
  have h : ∀ᵐ x : X n, ∀ᵐ y : Fin r → ℝ, p (join x y) :=
    Measure.ae_ae_of_ae_prod ((join_preserving n r).quasiMeasurePreserving.ae hp)
  have he := (Measure.quasiMeasurePreserving_smul (volume : Measure (X n))
    (inv_ne_zero P.hk.ne')).ae h
  filter_upwards [ae_restrict_of_ae he] with x hx
  exact ae_restrict_of_ae ((Measure.quasiMeasurePreserving_smul
    (volume : Measure (Fin r → ℝ)) P.hR.ne').ae hx)

theorem lift_raw (A : BaseSystem P C) {V : X (n+r) → X r} (hV : MemLp V 2)
    (hoff : ∀ z ∉ P.F, V z = 0) :
    ∀ᵐ x ∂volume.restrict P.base, ∀ᵐ y ∂volume.restrict (cell (0 : Lattice r)),
      ∀ j : Fin r, (A.lift (restrictField P hV)).h x j (fun i => y i) =
        ((P.k * V (P.pull x y) j : ℝ) : ℂ) := by
  have ha : ∀ᵐ z, P.extY (restrictField P hV) z = V z := by
    filter_upwards [(ae_restrict_iff' P.hF.measurableSet).mp
      (hV.restrict P.F).coeFn_toLp] with z hz
    by_cases h : z ∈ P.F
    · rw [Drum.extY, indicator_of_mem h]
      exact hz h
    · rw [Drum.extY, indicator_of_notMem h, hoff _ h]
  filter_upwards [A.represents (restrictField P hV),pull_ae P ha] with x hx he
  filter_upwards [hx,he] with y hy h
  intro j
  rw [hy]
  change ((P.k * P.extY (restrictField P hV) (P.pull x y) j : ℝ) : ℂ) = _
  rw [h]

def weighted (P : Drum n r) (l : Lattice r) (f : Fibers n r) (x : X n) (y : Torus r) :=
  ∑ j, Complex.I * (P.freq l j : ℂ) * (UnitAddTorus.mFourier (-l) y * f x j y)

theorem weighted_integral (P : Drum n r) (l : Lattice r) (f : Fibers n r) (x : X n) :
    Integrable (weighted P l f x) ∧
    (∫ y, weighted P l f x y) = fcoeff P f l x := by
  let M := UnitAddTorus.mFourier (-l)
  have hi (j : Fin r) : Integrable (fun y : Torus r =>
      Complex.I * (P.freq l j : ℂ) * (M y * f x j y)) := by
    have hj := (Lp.memLp (f x j)).integrable (by norm_num)
    exact (hj.bdd_mul M.continuous.aestronglyMeasurable (ae_of_all _ M.norm_coe_le_norm)).const_mul _
  refine ⟨integrable_finsetSum _ (fun i _ => hi i), ?_⟩
  unfold weighted
  rw [integral_finsetSum _ (fun j _ => hi j)]
  simp only [M, fcoeff, divCoeff, UnitAddTorus.mFourierCoeff, smul_eq_mul,
    integral_const_mul, Finset.mul_sum, mul_assoc]

def axis (j : Fin r) : ℝ →L[ℝ] X r :=
  (1 : ℝ →L[ℝ] ℝ).smulRight (EuclideanSpace.single j 1)

theorem axis_apply (j : Fin r) (u : ℝ) :
    axis j u = u • EuclideanSpace.single j (1 : ℝ) := rfl

namespace Cut
variable {H : X (n+r) → X (n+r)} {B t : ℝ} (D : Cut P H B t)

theorem scalar_mem (j : Fin r) : MemLp (axis j ∘ (P.k⁻¹ • D.g)) 2 :=
  (axis j).comp_memLp' (D.memg.const_smul _)

def scalarField (j : Fin r) := restrictField P (D.scalar_mem j)

theorem scalar_bound (j : Fin r) : ‖D.scalarField j‖ ^ 2 ≤ (P.k⁻¹)^2 * (t * B) := by
  refine (restrict_norm (P := P) (D.scalar_mem j)).trans ?_
  simp only [Function.comp_apply, axis_apply, norm_smul, Pi.smul_apply, smul_eq_mul,
    EuclideanSpace.single, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs, sq_abs, mul_pow]
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left D.energy (sq_nonneg _)

theorem scalar_raw (A : BaseSystem P C) (j : Fin r) :
    ∀ᵐ x ∂volume.restrict P.base, ∀ᵐ y ∂volume.restrict (cell (0 : Lattice r)),
      (A.lift (D.scalarField j)).h x j (fun i => y i) = (D.g (P.pull x y) : ℂ) := by
  have h := lift_raw A (D.scalar_mem j) (by
    intro z hz
    simp [axis_apply,(D.off z hz).2])
  filter_upwards [h] with x hx
  filter_upwards [hx] with y hy
  rw [scalarField, hy j]
  simp [axis_apply, P.hk.ne']

theorem rem_mem (hH : MemLp (ver n r ∘ H) 2) :
    MemLp ((ver n r ∘ H) - (ver n r ∘ D.G)) 2 :=
  hH.sub ((ver n r).comp_memLp' D.memG)

def remField (hH : MemLp (ver n r ∘ H) 2) := restrictField P (D.rem_mem hH)

theorem rem_bound (hH : MemLp (ver n r ∘ H) 2) (hm : MemLp H 2) :
    ‖D.remField hH‖ ^ 2 ≤ B / t := by
  refine (restrict_norm (P := P) (D.rem_mem hH)).trans (le_trans ?_ D.rem)
  apply integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
  · exact (hm.sub D.memG).norm.integrable_sq
  · filter_upwards with z
    simpa only [Pi.sub_apply,Function.comp_apply,map_sub] using ver_norm (n := n) (r := r)
      (H z - D.G z)

end Cut
end Packing.FiberChord
