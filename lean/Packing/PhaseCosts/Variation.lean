-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Packing.Core
public import Packing.PhaseCosts.Metric

@[expose] public noncomputable section
namespace Packing.PhaseCosts
open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable {b p : ι → ℝ} {l g u : ℝ} {W V U H : Mat ι}

theorem inv_comparison {B : Mat ι} (hb : ∀ i, 0 < b i) (hB : B.PosDef)
    (h : diagR (fun i => b i/2) ≤ B) :
    B⁻¹ ≤ diagR (fun i => 2 / b i) := by
  have hd := diag_pd (b := fun i => b i/2) fun i => half_pos (hb i)
  have he : (diagR (fun i => b i/2))⁻¹ = diagR (fun i => 2 / b i) := by
    apply Matrix.inv_eq_left_inv
    ext i j
    unfold diagR
    rw [Matrix.diagonal_mul]
    by_cases h' : i = j
    · subst j
      rw [Matrix.diagonal_apply_eq,Matrix.one_apply_eq,← Complex.ofReal_mul]
      have hp := hb i
      congr 1
      field_simp
    · simp [h']
  rw [← he,Matrix.nonsing_inv_eq_ringInverse,Matrix.nonsing_inv_eq_ringInverse]
  exact CStarAlgebra.antitoneOn_ringInverse hd.isStrictlyPositive hB.isStrictlyPositive h

omit [DecidableEq ι] in
theorem tr_eq (A : Mat ι) : tr A = ∑ i, (A i i).re := by
  simp [tr,Matrix.trace,Complex.re_sum]

theorem inv_charge {B : Mat ι} (hb : ∀ i, 0 < b i) (hB : B.PosDef)
    (h : diagR (fun i => b i/2) ≤ B) (hu : U.PosSemidef) :
    tr (B⁻¹ * U) ≤ ∑ i, 2 / b i * (U i i).re := by
  refine (tr_mul_mono (inv_comparison hb hB h) hu).trans_eq ?_
  rw [tr_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [diagR,Matrix.diagonal_mul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

omit [Fintype ι] [DecidableEq ι] in
theorem syl_diag (b : ι → ℝ) (W : Mat ι) (i : ι) :
    (syl b W i i).re = (W i i).re / (2 * b i) := by
  rw [syl,Matrix.of_apply,← two_mul,Complex.div_ofReal_re]

theorem speed (hb : ∀ i, 0 < b i) (hb' : ∀ i, b i ≤ 1)
    (hl : l ∈ Set.Ioo (0:ℝ) (1/8)) (hw : W.PosSemidef)
    (h : W ≤ diagR b * diagR b + diagR b * diagR b)
    (hd : ∀ i, (W i i).re = p i ^ 2 * g)
    (hu : U.PosSemidef) (hu' : ∀ i, (U i i).re = u) :
    tr (metric b l W) + 4 * tr ((metric b l W)⁻¹ * U) ≤
      (∑ i, b i) - l * ((∑ i, p i ^ 2) * g / 2) + 8 * (∑ i, (b i)⁻¹) * u := by
  have hs : (∑ i, p i ^ 2) * g / 2 ≤ tr (syl b W) := by
    rw [Finset.sum_mul, Finset.sum_div,tr_eq]
    refine Finset.sum_le_sum fun i _ => ?_
    have h0 := (Complex.nonneg_iff.mp (hw.diag_nonneg (i := i))).1
    rw [syl_diag,← hd i]
    exact div_le_div_of_nonneg_left h0 (mul_pos (by norm_num) (hb i)) (by linarith [hb' i])
  have he : tr (metric b l W) = (∑ i, b i) - l * tr (syl b W) := by
    rw [metric,tr,Matrix.trace_sub,Matrix.trace_smul,Complex.sub_re,Complex.real_smul,
      Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,diagR,Matrix.trace_diagonal,Complex.re_sum]
    simp [tr]
  have hi := inv_charge hb (metric_pd hb hl hw h) (half_le hb hl hw h) hu
  have hu'': (∑ i, 2 / b i * (U i i).re) = 2 * (∑ i, (b i)⁻¹) * u := by
    rw [Finset.mul_sum,Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [hu' i,div_eq_mul_inv]
  rw [hu''] at hi
  linarith only [he,hi,mul_le_mul_of_nonneg_left hs hl.1.le]

omit [Fintype ι] [DecidableEq ι] in
theorem syl_sub (b : ι → ℝ) (W V : Mat ι) : syl b (W-V) = syl b W - syl b V := by
  ext i j
  simp only [syl,Matrix.of_apply,Matrix.sub_apply,sub_div]

theorem jump_majorant (hb : ∀ i, 0 < b i) (hl : 0 ≤ l)
    (h : W-V ≤ H) : metric b l V - metric b l W ≤ l • syl b H := by
  rw [metric,metric,sub_sub_sub_cancel_left,← smul_sub,← syl_sub]
  have hc := ((Matrix.le_iff.mp (syl_mono hb h)).smul hl).nonneg
  rwa [smul_sub,sub_nonneg] at hc

theorem variation_charge {B : Mat ι} (hb : ∀ i, 0 < b i)
    (ha : ∀ i, p i ≠ 0 → 1/2 ≤ b i) (hl : 0 ≤ l)
    (hB : B.PosDef) (h : diagR (fun i => b i/2) ≤ B)
    (hh : H.PosSemidef) (hd : ∀ i, (H i i).re = p i ^ 2 * g) :
    tr (B⁻¹ * (l • syl b H)) ≤ 4 * l * (∑ i, p i ^ 2) * g := by
  have hp : 0 ≤ syl b H := by
    apply lyapunov (diag_pd hb) (syl_herm _ hh.isHermitian)
    rw [lyap_eq hb]
    exact hh.nonneg
  refine (inv_charge hb hB h (hp.posSemidef.smul hl)).trans ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Matrix.smul_apply,Complex.real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,syl_diag,hd i]
  by_cases hi : p i = 0
  · simp [hi]
  have h0 := (Complex.nonneg_iff.mp (hh.diag_nonneg (i := i))).1
  rw [hd i] at h0
  have h1 := ha i hi
  have h2 := hb i
  have h' : 2 / b i ≤ 4 := (div_le_iff₀ h2).mpr (by linarith)
  have hh' : p i^2 * g / (2*b i) ≤ p i^2*g :=
    div_le_self h0 (by linarith)
  refine (mul_le_mul h' (mul_le_mul_of_nonneg_left hh' hl)
    (mul_nonneg hl (div_nonneg h0 (by positivity))) (by norm_num)).trans_eq ?_
  ring

end Packing.PhaseCosts
