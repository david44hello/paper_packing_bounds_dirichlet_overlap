-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Construct the width dependent cells of section six with zero initial potential.
module
public import Packing.Core
public import Packing.Exterior.Weight

@[expose] public noncomputable section
open MeasureTheory Set Metric Filter Topology
open scoped ContDiff ENNReal
namespace Packing.Exterior
open Stability
open Filler
variable {d n : ℕ} {S F : Set (X d)} {K b J : ℝ} {C Q : Fin n → Set (X d)}

/-- The two-sided volume estimate of (ts:vols), including the total filler loss.
Both bounds apply to the very same cells used in the count inequality below. -/
theorem Cubes.volume_balance (h : Cubes S K b C Q) (ho : IsOpen S) (hb : Bornology.IsBounded S)
    (hp : 1 ≤ b) (hk : 1 ≤ K) :
    |(∑ i, (vol (Q i) - vol (filler (Q i) (smooth S b)))) - vol S| +
      (∑ i, loss (filler (Q i) (smooth S b))) ≤ (fillCost d K + K) * b * loss S := by
  let a := fun i => vol (Q i) - vol (filler (Q i) (smooth S b))
  let m := fun i => vol (S ∩ Q i)
  have he (i) : a i - m i = vol (Q i \ S) - vol (filler (Q i) (smooth S b)) := by
    have hi : vol (Q i \ S) + vol (Q i ∩ S) = vol (Q i) :=
      measureReal_sdiff_add_inter ho.measurableSet (h.bounded i).measure_lt_top.ne
    rw [inter_comm] at hi
    unfold a m
    linarith only [hi]
  have hh := h.cover ho hb
  have hv : |(∑ i, m i) - vol S| ≤ K * b * loss S := by
    unfold m
    exact abs_le.mpr ⟨by linarith only [hh.1], by linarith only [hh.2]⟩
  have hd := abs_sub_le (∑ i, a i) (∑ i, m i) (vol S)
  have hz : |(∑ i, a i) - ∑ i, m i| ≤ ∑ i, |vol (Q i \ S) - vol (filler (Q i) (smooth S b))| := by
    rw [← Finset.sum_sub_distrib]
    simp_rw [← he]
    exact Finset.abs_sum_le_sum_abs _ _
  change |(∑ i, a i) - vol S| + _ ≤ _
  linarith only [hv,hd,hz,h.fill ho hb hp hk]

def cells (F S : Set (X d)) (C Q : Fin n → Set (X d)) (b : ℝ) (i : Fin n) : Cell d :=
  ⟨Q i, kept F (Q i) (smooth S b), filler (Q i) (smooth S b), A S C b, 0⟩

theorem Cubes.localize (h : Cubes S K b C Q) (hd : 1 ≤ d) (he : Enclosed F S)
    (hp : 1 ≤ b) (hk : 1 ≤ K)
    (hj : K ≤ J) (ha : topCost d K ≤ J) (hl : slope d ≤ J) (h4 : 4 ≤ J)
    (hf : fillCost d K ≤ J) (hc : countCost d K 0 ≤ J) (hs : K * sumCost d K ≤ J) :
    Filler.Localization potentialCount F S (cells F S C Q b) J b (collar C Q b) (smooth S b) := by
  have bp : 0 < b := by linarith
  have hg := (smooth_diff he.outer he.bounded bp).continuous
  have hn := loss_ge_zero S
  have mono {c : ℝ} (h : c ≤ J) : c * b * loss S ≤ J * b * loss S := by gcongr
  have ha' := smooth_L1 he.outer he.bounded hp
  refine ⟨?_, fun _ _ hx => hx.1.1, fun x => (h.enlarged x).trans hj,
    h.total.trans (mul_le_mul_of_nonneg_right hj he.positive.le),
    (h.cover he.outer he.bounded).2.trans (add_le_add_right (mono hj) _),
    (h.fill he.outer he.bounded hp hk).trans (mono hf), ?_, ?_, h.collar_vol.1,
    h.collar_vol.2.trans (mono hj), hg, smooth_compact he.bounded bp, ?_,
    ha'.1, ha'.2.trans (mono h4), fun _ => Eventually.of_forall fun x hx =>
      h.support he.outer he.bounded bp x hx⟩
  · intro i
    refine ⟨h.cube i, h.bounded i, open_kept he.inner (h.op i) hg, open_filler (h.op i) hg,
      fun _ hx => hx.1.2, inter_subset_left, sep _ _ _,
      (penalty_cont (h.angle_diff he.outer he.bounded bp) Finset.univ).aestronglyMeasurable, ?_⟩
    exact Eventually.of_forall fun x => ⟨penalty_nonneg (angles S C b) Finset.univ x,
      (h.bound he.outer he.bounded bp x).trans (div_le_div_of_nonneg_right ha (sq_nonneg _))⟩
  · have hh := h.keep hd he hp hk (le_refl 0) (Potential.zero F le_rfl)
    simp only [potentialCount_zero, zero_add] at hh
    exact hh.trans (add_le_add_right (mono hc) _)
  · have hh := h.cost he hp hk (Potential.zero F (le_refl 0))
    simp only [zero_add, Pi.zero_apply, integral_zero] at hh
    refine hh.trans ?_
    rw [← mul_div_assoc, ← mul_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hs hn) bp.le
  · exact fun x y => (smooth_lip he.outer he.bounded bp x y).trans
      (mul_le_mul_of_nonneg_right hl dist_nonneg)

/-- All constants are fixed before the domain or width is chosen. -/
theorem section3IMS_of_covering (hd : 1 ≤ d) (h : Covering d) :
    ∃ J : ℝ, Section3IMS d potentialCount J := by
  obtain ⟨K,hk,hc⟩ := h
  obtain ⟨J,hj,ha,hl,h4,hf,hc',hs⟩ : ∃ J : ℝ, K ≤ J ∧ topCost d K ≤ J ∧
      slope d ≤ J ∧ 4 ≤ J ∧ fillCost d K ≤ J ∧ countCost d K 0 ≤ J ∧ K * sumCost d K ≤ J := by
    refine ⟨max K (max (topCost d K) (max (slope d) (max 4 (max (fillCost d K)
      (max (countCost d K 0) (K * sumCost d K)))))), ?_⟩
    simp [le_max_iff]
  refine ⟨J,hk.trans hj,?_⟩
  intro F S ho ho' hb hsub hv b hp
  obtain ⟨n,C,Q,hQ⟩ := hc ho' hb hv b hp
  exact ⟨n, cells F S C Q b, collar C Q b, smooth S b,
    hQ.localize hd ⟨ho,ho',hb,hsub,hv⟩ hp hk hj ha hl h4 hf hc' hs⟩

end Packing.Exterior
