-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Repeated Fourier trials for the cube estimate in section 3.
module
public import Packing.Core
public import Packing.RepeatedTrials.Window
public import Packing.GramFactor.Parseval

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ComplexConjugate InnerProductSpace
namespace Packing.RepeatedTrials
open Classical Stability
variable {d n k r : ℕ} {R b A δ M : ℝ}

open GramFactor

def P (κ : Cutoffs) (x : X d) := κ.P (‖transverse x‖^2)

theorem P_mem (κ : Cutoffs) (x : X d) : P κ x ∈ Icc (0:ℝ) 1 := κ.rangeP _

theorem transverse_contract (p q : X d) :
    ‖transverse p - transverse q‖ ≤ ‖p-q‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [transverse, PiLp.sub_apply]
  split
  · simp [sq_nonneg]
  · exact le_rfl

theorem P_lipschitz (κ : Cutoffs) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ p q : X d, ‖P κ p - P κ q‖ ≤ L * ‖p-q‖ := by
  let g := fun x : ℝ => κ.P (x^2)
  have hg : ContDiff ℝ 1 g := (κ.smooth.of_le (by simp)).comp (by fun_prop)
  obtain ⟨D,hD⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0:ℝ) 1) (hg.continuous_deriv le_rfl).continuousOn
  have hD' : 0 ≤ D := (norm_nonneg _).trans (hD 0 ⟨le_rfl,zero_le_one⟩)
  let a := fun p : X d => min ‖transverse p‖ 1
  have ha (p) : a p ∈ Icc (0:ℝ) 1 := ⟨le_min (norm_nonneg _) zero_le_one,min_le_right _ _⟩
  have hpa (p) : P κ p = g (a p) := by
    by_cases h : ‖transverse p‖ ≤ 1
    · simp [a,min_eq_left h,g,P]
    · unfold P g a
      rw [min_eq_right (le_of_not_ge h),κ.far _ (by nlinarith),κ.far _ (by norm_num)]
  refine ⟨D,hD',fun p q => ?_⟩
  rw [hpa, hpa]
  refine ((convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_deriv_le
    (fun x _ => hg.differentiable (by simp) x) hD (ha q) (ha p)).trans
    (mul_le_mul_of_nonneg_left ?_ hD')
  refine le_trans ?_ ((abs_norm_sub_norm_le (transverse p) (transverse q)).trans
    (transverse_contract _ _))
  unfold a
  rw [Real.norm_eq_abs]
  simp only [min_def]
  split_ifs <;> apply abs_le.mpr <;>
    constructor <;> linarith [le_abs_self (‖transverse p‖ - ‖transverse q‖),
      neg_le_abs (‖transverse p‖ - ‖transverse q‖)]

theorem wave_sub (R : ℝ) (p q : Lattice d) : wave R (p-q) = wave R p - wave R q := by
  ext i
  simp [wave,mul_sub]

def axialSymbol (κ : Cutoffs) (R : ℝ) (p : Lattice d) : ℂ :=
  ∫ y : ℝ, (κ.K y : ℂ) * conj (character R p (axial d y))

theorem continuous_axial (d : ℕ) : Continuous (axial d) := by
  unfold axial
  refine (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).comp
    (f := fun s : ℝ => fun i : Fin d => if i.val = 0 then s else 0) ?_
  apply continuous_pi
  intro i
  split_ifs <;> fun_prop

def momentCost (κ : Cutoffs) := ∫ y : ℝ, ‖y‖ * ‖κ.K y‖

theorem moment_nonneg (κ : Cutoffs) : 0 ≤ momentCost κ :=
  integral_nonneg fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)

theorem axialSymbol_sub (κ : Cutoffs) (R : ℝ) (p : Lattice d) :
    ‖axialSymbol κ R p - 1‖ ≤ (d:ℝ) * momentCost κ * ‖wave R p‖ := by
  let g := fun y : ℝ => (κ.K y : ℂ) * conj (character R p (axial d y))
  have hi : Integrable g := by
    apply (κ.K.integrable.norm).mono'
    · exact (κ.K.continuous.ofReal.mul
        ((character_continuous R p).comp (continuous_axial d)).star).aestronglyMeasurable
    · filter_upwards with y
      simp [g]
  have hj : Integrable (fun y => (κ.K y : ℂ)) := κ.K.integrable.ofReal
  have hj' : (∫ y, (κ.K y : ℂ)) = 1 := by rw [integral_complex_ofReal,κ.probability]; simp
  have hw : Integrable (fun y : ℝ => ‖y‖ * ‖κ.K y‖) := by
    simpa using κ.K.integrable_pow_mul volume 1
  unfold axialSymbol momentCost
  rw [← hj', ← integral_sub hi hj, ← integral_const_mul, ← integral_mul_const]
  refine norm_integral_le_of_norm_le ((hw.const_mul _).mul_const _) (Eventually.of_forall ?_)
  intro y
  have ha : ‖⟪wave R p, axial d y⟫_ℝ‖ ≤ (d:ℝ) * (‖wave R p‖ * ‖y‖) := by
    rw [PiLp.inner_apply]
    refine (norm_sum_le _ _).trans ?_
    refine le_trans (b := ∑ _ : Fin d, ‖wave R p‖ * ‖y‖) ?_ (by simp)
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Real.inner_apply,norm_mul]
    exact mul_le_mul (PiLp.norm_apply_le _ _) (by
      simp only [axial, WithLp.ofLp_toLp]
      split <;> simp) (norm_nonneg _) (norm_nonneg _)
  have ht : ‖conj (character R p (axial d y)) - 1‖ ≤ (d:ℝ) * (‖wave R p‖ * ‖y‖) := by
    rw [← map_one (starRingEnd ℂ), ← map_sub, RCLike.norm_conj]
    exact Real.norm_exp_I_mul_ofReal_sub_one_le.trans ha
  dsimp only [g]
  rw [← mul_sub_one, norm_mul, Complex.norm_real]
  exact (mul_le_mul_of_nonneg_left ht (norm_nonneg _)).trans_eq (by ring)

/-- Fourier multiplier of P g P, with the Fourier coefficient of f factored out. -/
def B (κ : Cutoffs) (R : ℝ) (p q : Lattice d) :=
  (P κ (wave R p) : ℂ) * (P κ (wave R q) : ℂ) * axialSymbol κ R (p-q)

def diag (κ : Cutoffs) (R : ℝ) (p : Lattice d) := (P κ (wave R p) : ℂ)^2

theorem P_norm (κ : Cutoffs) (p : X d) : ‖(P κ p : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (P_mem κ _).1]
  exact (P_mem κ _).2

theorem diag_le (κ : Cutoffs) (R : ℝ) (p : Lattice d) : ‖diag κ R p‖ ≤ 1 := by
  rw [diag,norm_pow]
  exact pow_le_one₀ (norm_nonneg _) (P_norm κ _)

theorem B_lipschitz (κ : Cutoffs) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ R : ℝ, ∀ p q : Lattice d,
      ‖B κ R p q - diag κ R p‖ ≤ L * ‖wave R (p-q)‖ := by
  obtain ⟨L,hL,h⟩ := P_lipschitz (d := d) κ
  refine ⟨d * momentCost κ + L, add_nonneg (mul_nonneg (Nat.cast_nonneg _) (moment_nonneg _))
    hL, fun R p q => ?_⟩
  let x : ℂ := P κ (wave R p)
  let y : ℂ := P κ (wave R q)
  have hx : ‖x‖ ≤ 1 := P_norm _ _
  have hy : ‖y‖ ≤ 1 := P_norm _ _
  have hxy : ‖x*y‖ ≤ 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hx).trans hy
  have he : B κ R p q - diag κ R p =
      (x*y) * (axialSymbol κ R (p-q) - 1) + x * (y - x) := by unfold B diag x y; ring
  rw [he, add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hxy).trans (axialSymbol_sub _ _ _)
  · rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) hx).trans ?_
    unfold x y
    rw [norm_sub_rev, ← Complex.ofReal_sub, Complex.norm_real, wave_sub]
    exact h _ _

end Packing.RepeatedTrials
