-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Section 3. Finite Fourier factors for the signed comparison.
module
public import Packing.Core
public import Packing.GramFactor.Coordinates
public import Packing.GramFactor.Parseval

@[expose] public noncomputable section
open MeasureTheory Set Filter
namespace Packing.GramFactor
open Classical Stability Stability.Fourier Stability.Diagonal
variable {d : ℕ} {R M l : ℝ} {U : X d → ℝ}

theorem l2_sq {μ : Measure (X d)} (v : Lp ℂ 2 μ) :
    ‖v‖^2 = ∫ x, ‖v x‖^2 ∂μ := by
  have hn (z : ℂ) : inner ℂ z z = (↑(‖z‖^2) : ℂ) := by
    rw [Complex.ofReal_pow,inner_self_eq_norm_sq_to_K]; rfl
  apply Complex.ofReal_inj.mp
  rw [Complex.ofReal_pow,← RCLike.ofReal_eq_complex_ofReal,← inner_self_eq_norm_sq_to_K,
    L2.inner_def]
  simp_rw [hn]
  rw [integral_complex_ofReal]
  rfl

/-- Factor a single nonnegative weighted form by taking the square root of the
weight and restricting to the span of the resulting finite family in L². -/
theorem weighted_coordinates (T : Finset (Lattice d)) (hr : 0 < R) (hl : 0 ≤ l)
    (hU : Potential (cube d R) U M) (p : X d → ℝ) :
    ∃ n : ℕ, ∃ Z : Lattice d → Output n, ∀ x : Lattice d → ℂ,
      ‖push T Z x‖^2 =
        l * average R (fun y => U y * ‖poly R p (embed T x) y‖^2) := by
  let μ := volume.restrict (cube d R)
  let _ : IsFiniteMeasure μ := finite_cell d R
  let w := fun y => Real.sqrt (l * U y / R^d)
  let Y := fun i y => (w y : ℂ) * ((p (wave R i) : ℂ) * character R i y)
  have hw : AEMeasurable w μ :=
    ((aemeasurable_const.mul hU.1.aemeasurable).div_const _).sqrt
  have hy (i : Lattice d) : MemLp (Y i) 2 μ := by
    refine MemLp.of_bound ?_ (Real.sqrt (l * M / R^d) * ‖(p (wave R i) : ℂ)‖) ?_
    · exact hw.complex_ofReal.aestronglyMeasurable.mul
        (aestronglyMeasurable_const.mul (character_continuous R i).aestronglyMeasurable)
    · filter_upwards [hU.2] with y h
      simp only [Y,w,norm_mul,character_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h.2 hl)
          (pow_nonneg hr.le _))) (abs_nonneg _)
  let V := fun i => (hy i).toLp (Y i)
  obtain ⟨n,Z,hZ⟩ := finite_coordinates T V
  refine ⟨n,Z,fun x => ?_⟩
  have hcol : ∀ᵐ y ∂μ, ∀ i, (x i • V i : Lp ℂ 2 μ) y = x i * Y i y := by
    apply ae_all_iff.mpr
    intro i
    filter_upwards [Lp.coeFn_smul (x i) (V i),(hy i).coeFn_toLp] with y h h'
    change (x i • V i : Lp ℂ 2 μ) y = x i * V i y at h
    have hv : V i y = Y i y := h'
    rw [h,hv]
  have hsum : ∀ᵐ y ∂μ, (∑ i ∈ T, x i • V i : Lp ℂ 2 μ) y =
      (w y : ℂ) * poly R p (embed T x) y := by
    filter_upwards [Lp.coeFn_fun_finsetSum T (fun i => x i • V i),hcol] with y h h'
    rw [h,poly_embed,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [h' i,smul_eq_mul]
    unfold Y
    ring
  rw [hZ,l2_sq,Stability.average,← integral_div,← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [hsum,hU.2] with y h h'
  rw [h,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  unfold w
  rw [Real.sq_sqrt (div_nonneg (mul_nonneg hl h'.1) (pow_nonneg hr.le _))]
  ring

/-- The two signed Gram forms on a finite set of modes, with the joint norm
bound. This works for any field g in [0,1] on the cell. -/
theorem joint (T : Finset (Lattice d)) (hr : 0 < R) (hl : 0 ≤ l) (hM : 0 ≤ M)
    {g : X d → ℝ} (hg : Potential (cube d R) g 1) (hU : Potential (cube d R) U M)
    (p : X d → ℝ) (hp : ∀ v, p v ∈ Icc (0 : ℝ) 1) :
    ∃ n : ℕ, ∃ s : Fin n → Bool, ∃ Z : Lattice d → Output n, ∀ x : Lattice d → ℂ,
      positiveHalf s (push T Z x) =
          l * average R (fun y => g y * ‖poly R p (embed T x) y‖^2) ∧
      negativeHalf s (push T Z x) = potentialForm R U (embed T x) ∧
      ‖push T Z x‖^2 ≤ (l+M) * ∑ i ∈ T, ‖x i‖^2 := by
  obtain ⟨n,A,hA⟩ := weighted_coordinates T hr hl hg p
  obtain ⟨m,B,hB⟩ := weighted_coordinates T hr zero_le_one hU (fun _ => 1)
  obtain ⟨s,Z,hZ⟩ := join_coordinates T A B
  refine ⟨n+m,s,Z,fun x => ?_⟩
  have ha := (hZ x).1.trans (hA x)
  have hb := (hZ x).2.trans (hB x)
  rw [one_mul] at hb
  refine ⟨ha,hb,?_⟩
  rw [← halves s,ha,hb,add_mul]
  have h := weighted_bound T hr zero_le_one hg p hp x
  rw [one_mul] at h
  exact add_le_add (mul_le_mul_of_nonneg_left h hl)
    (weighted_bound T hr hM hU (fun _ => 1) (fun _ => ⟨zero_le_one,le_rfl⟩) x)

/-- The Fourier input for the signed comparison in §3. The construction works
in every dimension and needs no additional smoothing assumption. -/
theorem factors (d : ℕ) (κ : Cutoffs) : Stability.Fourier.Factors d κ := by
  intro M R l hM hr hl f U hf hu
  obtain ⟨hg,he⟩ := smoothing κ hr hf
  exact ⟨he,fun T => joint T hr hl.1.le hM.le hg hu
    (fun v => κ.P (‖transverse v‖^2)) (fun v => κ.rangeP _)⟩

/-- The resulting compression for use in the signed comparison. -/
theorem compressible (d : ℕ) (κ : Cutoffs) : Stability.Compressible d κ :=
  Stability.Fourier.compression (factors d κ)

end Packing.GramFactor
