-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Packing.Core
public import Packing.PhaseCosts.Variation

@[expose] public noncomputable section
namespace Packing.PhaseCosts
open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Both normalizations of a generalized eigenbasis. Reversing the comparison
inverts the relative eigenvalues, with multiplicities unchanged. -/
structure Relative (B C : Mat ι) where
  α : ι → ℝ
  pos : ∀ i, 0 < α i
  Q : Mat ι
  P : Mat ι
  left : Q * Qᴴ = B⁻¹
  right : P * Pᴴ = C⁻¹
  unitLeft : Qᴴ * B * Q = 1
  unitRight : Pᴴ * C * P = 1
  toRight : Qᴴ * C * Q = diagR α
  toLeft : Pᴴ * B * P = diagR (fun i => (α i)⁻¹)

/-- The logarithmic bound for the junction cost in the high-frequency paper, version 2, §2, immediately
following the definition of d(A,B). -/
def logCost {B C : Mat ι} (r : Relative B C) := (∑ i, |Real.log (r.α i)|) / 2

theorem relative_half {B C H : Mat ι} {α : ι → ℝ}
    (Q : Mat ι) (h1 : Q * Qᴴ = B⁻¹) (h2 : Qᴴ * B * Q = 1)
    (h3 : Qᴴ * C * Q = diagR α) (h4 : C - B ≤ H) (h5 : H.PosSemidef) :
    (∑ i, max (α i - 1) 0) ≤ tr (B⁻¹ * H) := by
  have hm : Qᴴ * (C - B) * Q ≤ Qᴴ * H * Q := by
    have h := (Matrix.le_iff.mp h4).conjTranspose_mul_mul_same Q
    rwa [mul_sub,sub_mul,← Matrix.le_iff] at h
  rw [mul_sub,sub_mul,h2,h3] at hm
  have he : tr (B⁻¹ * H) = tr (Qᴴ * H * Q) := by
    rw [tr,tr,trace_mul_cycle _ H Q,h1]
  rw [he,tr_eq]
  refine Finset.sum_le_sum fun i _ => max_le ?_ ?_
  · have h := (Complex.nonneg_iff.mp ((Matrix.le_iff.mp hm).diag_nonneg (i := i))).1
    simpa only [Matrix.sub_apply,diagR,Matrix.diagonal_apply_eq,Matrix.one_apply_eq,
      Complex.sub_re,Complex.ofReal_re,Complex.one_re,sub_nonneg] using h
  · exact (Complex.nonneg_iff.mp ((h5.conjTranspose_mul_mul_same Q).diag_nonneg (i := i))).1

theorem relative_bound {B C H : Mat ι} (r : Relative B C)
    (hh : H.PosSemidef) (hp : C-B ≤ H) (hm : B-C ≤ H) :
    logCost r ≤ (tr (B⁻¹ * H) + tr (C⁻¹ * H)) / 2 := by
  have h1 := relative_half r.Q r.left r.unitLeft r.toRight hp hh
  have h2 := relative_half r.P r.right r.unitRight r.toLeft hm hh
  refine div_le_div_of_nonneg_right (le_trans ?_ (add_le_add h1 h2)) (by norm_num)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have h := Real.log_le_sub_one_of_pos (r.pos i)
  have h' := Real.log_le_sub_one_of_pos (inv_pos.mpr (r.pos i))
  rw [Real.log_inv] at h'
  exact abs_le.mpr ⟨neg_le.mp (h'.trans ((le_max_left _ _).trans
    (le_add_of_nonneg_left (le_max_right _ _)))),h.trans ((le_max_left _ _).trans
    (le_add_of_nonneg_right (le_max_right _ _)))⟩

/-- A single jump can be paid for by a positive majorant of the source
difference. Only the active support is used, so there is no τ loss. -/
theorem junction {b p : ι → ℝ} {l g : ℝ} {W V H : Mat ι}
    (hb : ∀ i, 0 < b i) (ha : ∀ i, p i ≠ 0 → 1/2 ≤ b i)
    (hl : l ∈ Set.Ioo (0:ℝ) (1/8))
    (hw : W.PosSemidef) (hw' : W ≤ diagR b * diagR b + diagR b * diagR b)
    (hv : V.PosSemidef) (hv' : V ≤ diagR b * diagR b + diagR b * diagR b)
    (hh : H.PosSemidef) (hd : ∀ i, (H i i).re = p i ^ 2 * g)
    (h1 : V - W ≤ H) (h2 : W - V ≤ H)
    (r : Relative (metric b l W) (metric b l V)) :
    logCost r ≤ 4 * l * (∑ i, p i ^ 2) * g := by
  have hp : 0 ≤ syl b H := by
    apply lyapunov (diag_pd hb) (syl_herm _ hh.isHermitian)
    rw [lyap_eq hb]
    exact hh.nonneg
  have h := relative_bound r (hp.posSemidef.smul hl.1.le)
    (jump_majorant hb hl.1.le h2) (jump_majorant hb hl.1.le h1)
  have hwc := variation_charge hb ha hl.1.le (metric_pd hb hl hw hw') (half_le hb hl hw hw') hh hd
  have hvc := variation_charge hb ha hl.1.le (metric_pd hb hl hv hv') (half_le hb hl hv hv') hh hd
  linarith only [h,hwc,hvc]

end Packing.PhaseCosts
