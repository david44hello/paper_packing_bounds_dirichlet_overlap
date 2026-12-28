-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Repeated Fourier trials for the cube estimate in section 3.
module
public import Packing.Core
public import Packing.RepeatedTrials.Rows
public import Packing.RepeatedTrials.Convolution

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ComplexConjugate InnerProductSpace
namespace Packing.RepeatedTrials
open Classical Stability
variable {d n k r : ℕ} {R b A δ M : ℝ}

open GramFactor Stability.Fourier
variable {f : X d → ℝ} {κ : Cutoffs}

theorem high_cost (hb : b ∈ Ioo (0 : ℝ) (1/8))
    {I : Finset (Lattice d)} (hi : ∀ p ∈ I, b ≤ deviation (wave R p))
    (a : Modes d) (ha : a.support ⊆ I) :
    (∑ p ∈ I \ low R I, ‖a p‖^2) ≤ weightForm R b a := by
  rw [← sum_weight ha]
  refine (Finset.sum_le_sum (g := fun p => m R b p * ‖a p‖^2) ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
      (fun p hp _ => mul_nonneg ((floor_pos hb).le.trans (m_floor hb (hi p hp))) (sq_nonneg _)))
  intro p hp
  have hh := Finset.mem_sdiff.mp hp
  have hx : 2 < ‖wave R p‖ := lt_of_not_ge (fun h => hh.2 (Finset.mem_filter.mpr ⟨hh.1,h⟩))
  have hy : 1 ≤ deviation (wave R p) := by
    unfold deviation
    exact le_trans (by nlinarith) (le_abs_self _)
  rw [m, weight, ite_eq_left hy]
  exact le_mul_of_one_le_left (sq_nonneg _) hy

theorem cross_bound (t : ℝ) (ht : 0 ≤ t) (u v : ℂ) :
    t * ‖u‖^2 ≤ t * ‖u-v‖^2 + 2 * ((t : ℂ) * (conj v * u)).re := by
  have he : ‖u-v‖^2 = ‖u‖^2 - 2 * (conj v * u).re + ‖v‖^2 := by
    simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.sub_re,
      Complex.sub_im,Complex.mul_re,Complex.conj_re,Complex.conj_im]
    ring
  rw [he,Complex.re_ofReal_mul]
  linarith [mul_nonneg ht (sq_nonneg ‖v‖)]

theorem square_int {g : X d → ℝ} (hg : Potential (cube d R) g 1)
    {u : X d → ℂ} (hu : Continuous u) :
    Integrable (fun x => g x * ‖u x‖^2) (volume.restrict (cube d R)) := by
  apply (integrable_cell (hu.norm.pow 2)).mono' (hg.1.mul (hu.norm.pow 2).aestronglyMeasurable)
  filter_upwards [hg.2] with x hx
  change ‖g x * ‖u x‖^2‖ ≤ ‖u x‖^2
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hx.1 (sq_nonneg _))]
  exact mul_le_of_le_one_left (sq_nonneg _) hx.2

/-- Positivity saves a support argument at the band edge. For the decomposition
u = low + high, W[u] = W[high] + 2 Re W(low,u) - W[low]. -/
theorem perturbation_bound (κ : Cutoffs) (hR : 0 < R)
    (hf : Potential (cube d R) f 1) (hb : b ∈ Ioo (0 : ℝ) (1/8))
    {I : Finset (Lattice d)} (hi : ∀ p ∈ I, b ≤ deviation (wave R p))
    (a : Modes d) (ha : a.support ⊆ I) :
    perturbation κ R f a ≤ weightForm R b a + 2 * pairing I R (raw κ R f) a := by
  let g := smoothField κ R f
  have hg : Potential (cube d R) g 1 := (smoothing κ hR hf).1
  let u := bandPoly κ R I a
  let v := bandPoly κ R (low R I) a
  let H := I \ low R I
  let w := bandPoly κ R H a
  have huv (x) : w x = u x - v x := by
    apply eq_sub_iff_add_eq.mpr
    exact Finset.sum_sdiff (Finset.filter_subset _ _) (f := fun i =>
      (P κ (wave R i) : ℂ) * a i * character R i x)
  have hu : Continuous u := bandPoly_cont _ _ _ _
  have hv : Continuous v := bandPoly_cont _ _ _ _
  have hw : Continuous w := bandPoly_cont _ _ _ _
  let t := fun x => (g x : ℂ) * (conj (v x) * u x)
  have ht : Integrable t (volume.restrict (cube d R)) := int_mul hg (hv.star.mul hu)
  have hin : (∫ x in cube d R, g x * ‖u x‖^2) ≤
      (∫ x in cube d R, g x * ‖w x‖^2) + 2 * (∫ x in cube d R, t x).re := by
    have hte : (∫ x in cube d R, t x).re = (∫ x in cube d R, (t x).re) :=
      (integral_re ht).symm
    have ht' : Integrable (fun x => (t x).re) (volume.restrict (cube d R)) := ht.re
    rw [hte, ← integral_const_mul, ← integral_add (square_int hg hw)
      (ht'.const_mul _)]
    refine integral_mono_ae (square_int hg hu) ((square_int hg hw).add (ht'.const_mul _)) ?_
    filter_upwards [hg.2] with x hx
    change g x * ‖u x‖^2 ≤ g x * ‖w x‖^2 + 2 * (t x).re
    rw [huv]
    exact cross_bound _ hx.1 _ _
  have hupper : average R (fun x => g x * ‖w x‖^2) ≤ weightForm R b a := by
    unfold w
    rw [bandPoly_eq]
    exact (weighted_bound H hR zero_le_one hg (P κ) (P_mem κ) a).trans
      ((one_mul _).le.trans (high_cost hb hi a ha))
  have hl : pairing I R (raw κ R f) a = (∫ x in cube d R, t x).re / R^d := by
    rw [pairing, ← low_integral κ hR hf I a, ← Complex.ofReal_inv, Complex.re_ofReal_mul,
      inv_mul_eq_div]
  have he : poly R (P κ) a = u := by
    unfold u
    rw [bandPoly_eq]
    have hx : embed I a = a := by
      ext p
      by_cases hp : p ∈ I
      · exact embed_at _ hp
      · rw [Finsupp.notMem_support_iff.mp (fun h => hp (support_le a h)),
          Finsupp.notMem_support_iff.mp (fun h => hp (ha h))]
    rw [hx]
  change average R (fun x => g x * ‖poly R (P κ) a x‖^2) ≤ _
  rw [he, hl]
  unfold Stability.average at hupper ⊢
  have hh := div_le_div_of_nonneg_right hin (pow_pos hR d).le
  rw [add_div,mul_div_assoc] at hh
  exact hh.trans (add_le_add hupper le_rfl)

end Packing.RepeatedTrials
