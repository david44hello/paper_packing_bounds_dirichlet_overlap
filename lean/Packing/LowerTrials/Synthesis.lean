-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Construct the isometric Fourier synthesis and identify the high remainder in physical space.
module
public import Packing.Core
public import Packing.LowerTrials.Parts
public import Packing.GramFactor.Parseval

@[expose] public noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace Packing.LowerTrials
open Filler
variable {d n K J a : ℕ} {R t γ b A C : ℝ} {Z : Cell d}

abbrev Physical (d : ℕ) := Lp ℂ 2 (volume : Measure (X d))

def atom (R : ℝ) (p : Lattice d) (x : X d) :=
  phase (frequency R p) x / (Real.sqrt (R^d) : ℂ)

theorem atom_mem (R : ℝ) (p : Lattice d) :
    MemLp ((cube d R).indicator (atom R p)) 2 := by
  apply (memLp_indicator_iff_restrict (cube_open d R).measurableSet.nullMeasurableSet).mpr
  have hc : Continuous (atom R p) := by unfold atom phase wave; fun_prop
  exact (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr
    (GramFactor.integrable_cell (hc.norm.pow 2))

def basisFn (R : ℝ) (p : Lattice d) : Physical d := (atom_mem R p).toLp _

theorem basisFn_ae (R : ℝ) (p : Lattice d) :
    basisFn R p =ᵐ[volume] (cube d R).indicator (atom R p) := (atom_mem R p).coeFn_toLp

theorem phase_eq (R : ℝ) (p : Lattice d) (x : X d) :
    phase (frequency R p) x = GramFactor.character R p x := by
  have he : frequency R p = Stability.wave R p := by
    ext i
    simp [frequency, Stability.wave]
    ring
  rw [he]
  rfl

theorem orthonormal (d : ℕ) (hR : 0 < R) :
    Orthonormal ℂ (basisFn R : Lattice d → Physical d) := by
  rw [orthonormal_iff_ite]
  intro i j
  have he : ⟪basisFn R i,basisFn R j⟫_ℂ =
      (∫ x in cube d R, ⟪GramFactor.character R i x,GramFactor.character R j x⟫_ℂ) /
        ((R^d : ℝ) : ℂ) := by
    rw [L2.inner_def, ← integral_div, ← integral_indicator (cube_open d R).measurableSet]
    apply integral_congr_ae
    filter_upwards [basisFn_ae R i,basisFn_ae R j] with x hx hy
    rw [hx, hy]
    by_cases h : x ∈ cube d R
    · rw [indicator_of_mem h, indicator_of_mem h, indicator_of_mem h,
        RCLike.inner_apply,RCLike.inner_apply,atom,atom,phase_eq,phase_eq,
        map_div₀, Complex.conj_ofReal, div_mul_div_comm, ← sq, ← Complex.ofReal_pow,
        Real.sq_sqrt (by positivity)]
    · simp [indicator_of_notMem h]
  rw [he, GramFactor.character_inner hR]
  split <;> simp [hR.ne']

/-- Synthesis is an isometry on all square summable sequences. -/
def synthL (d : ℕ) (hR : 0 < R) : Coeff d →ₗᵢ[ℂ] Physical d :=
  (orthonormal d hR).orthogonalFamily.linearIsometry

theorem synthL_single (hR : 0 < R) (p : Lattice d) (c : ℂ) :
    synthL d hR (lp.single 2 p c) = c • basisFn R p := by
  rw [synthL, OrthogonalFamily.linearIsometry_apply_single, LinearIsometry.toSpanSingleton_apply]

theorem cut_sum (I : Finset (Lattice d)) (u : Coeff d) :
    cut I u = ∑ i, lp.single 2 (index I i) (u (index I i)) := by
  apply lp.ext
  funext p
  rw [cut_at, FunLike.coe_sum, Finset.sum_apply]
  by_cases hp : p ∈ I
  · rw [ite_eq_left hp]
    obtain ⟨i,rfl⟩ := index_exists hp
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ h
      simp [Pi.single_eq_of_ne ((index_inj I).ne h.symm)]
    · simp
  · rw [ite_eq_right hp]
    symm
    exact Finset.sum_eq_zero fun i _ => by
      have hn : p ≠ index I i := fun he => hp (he ▸ index_mem I i)
      simp [Pi.single_eq_of_ne hn]

theorem synthL_cut (hR : 0 < R) (I : Finset (Lattice d)) (u : Coeff d) :
    ∀ᵐ x ∂volume, x ∈ cube d R → synthL d hR (cut I u) x = synth R I u x := by
  rw [cut_sum, map_sum]
  simp_rw [synthL_single]
  let v := fun i => u (index I i) • basisFn R (index I i)
  have hv (i) : ∀ᵐ x ∂volume, x ∈ cube d R →
      v i x = u (index I i) * phase (frequency R (index I i)) x / (Real.sqrt (R^d) : ℂ) := by
    filter_upwards [basisFn_ae R (index I i),
      Lp.coeFn_smul (u (index I i)) (basisFn R (index I i))] with x hx hs
    intro h
    rw [show v i x = _ from hs, Pi.smul_apply, hx, indicator_of_mem h, atom,
      smul_eq_mul, mul_div_assoc]
  filter_upwards [Lp.coeFn_finsetSum Finset.univ v, ae_all_iff.mpr hv] with x hx h
  intro hm
  change (∑ i, v i) x = _
  rw [hx, Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => h i hm

variable {W : Density d A}

def cost (W : Density d A) (hR : 0 < R) (u : Coeff d) :=
  ∫ x, ‖W.apply (synthL d hR u) x‖ ^ 2

theorem residual (hs : Function.support W.val ⊆ cube d R)
    (hR : 0 < R) (u : Coeff d) (I : Finset (Lattice d)) :
    Residual R I u W (synthL d hR u) (cost W hR u) := by
  let l := synthL d hR
  let y := l (u-cut I u)
  refine ⟨Lp.memLp _,rfl,y,Lp.memLp _,?_,?_⟩
  · rw [← norm_toLp (Lp.memLp y), Lp.toLp_coeFn]
    exact congrArg (fun x : ℝ => x^2) (l.norm_map _)
  · rw [W.ae]
    filter_upwards [synthL_cut hR I u,Lp.coeFn_sub (l u) (l (cut I u))] with x hx he
    intro h
    change l u x = l (u-cut I u) x + _
    rw [map_sub, he, Pi.sub_apply, ← hx (hs h), sub_add_cancel]


def multiply (W : Density d A) : Physical d →ₗ[ℂ] Physical d where
  toFun v := (W.mem (Lp.memLp v)).toLp _
  map_add' v w := by
    apply Lp.ext
    filter_upwards [(W.mem (Lp.memLp (v+w))).coeFn_toLp, (W.mem (Lp.memLp v)).coeFn_toLp,
      (W.mem (Lp.memLp w)).coeFn_toLp, Lp.coeFn_add v w,
      Lp.coeFn_add ((W.mem (Lp.memLp v)).toLp _) ((W.mem (Lp.memLp w)).toLp _)]
      with x hx hv hw he hy
    rw [hx,hy,Pi.add_apply,hv,hw,Density.apply, he, Pi.add_apply, mul_add]
    rfl
  map_smul' c v := by
    apply Lp.ext
    filter_upwards [(W.mem (Lp.memLp (c • v))).coeFn_toLp, (W.mem (Lp.memLp v)).coeFn_toLp,
      Lp.coeFn_smul c v,Lp.coeFn_smul c ((W.mem (Lp.memLp v)).toLp _)]
      with x hx hv he hy
    simp only [RingHom.id_apply, hx, hy, Pi.smul_apply, hv, Density.apply, he, smul_eq_mul]
    ring

theorem mult_norm (W : Density d A) (v : Physical d) :
    ‖multiply W v‖ ^ 2 = ∫ x, ‖W.apply v x‖ ^ 2 := norm_toLp (W.mem (Lp.memLp v))

theorem mult_bound (W : Density d A) (v : Physical d) : ‖multiply W v‖ ^ 2 ≤ A * ‖v‖ ^ 2 := by
  rw [mult_norm]
  have he := W.bound_energy (Lp.memLp v)
  rwa [← norm_toLp (Lp.memLp v), Lp.toLp_coeFn] at he

theorem cost_continuous (W : Density d A) (hR : 0 < R) : Continuous (cost W hR) := by
  have hA : 0 ≤ A := (W.nonneg 0).trans (W.bound 0)
  have h : Continuous (multiply W) := by
    refine ((multiply W).mkContinuous (Real.sqrt A) ?_).continuous
    intro v
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt hA]
    exact mult_bound W _
  simp only [show cost W hR = fun u => ‖multiply W (synthL d hR u)‖ ^ 2 from
    funext fun _ => (mult_norm _ _).symm]
  exact (h.comp (synthL d hR).continuous).norm.pow 2

theorem cost_le (W : Density d A) (hR : 0 < R) (u : Coeff d) :
    cost W hR u ≤ A * ‖u‖ ^ 2 := by
  unfold cost
  rw [← mult_norm]
  simpa using mult_bound W (synthL d hR u)

end Packing.LowerTrials
