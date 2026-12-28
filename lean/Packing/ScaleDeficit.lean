-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Packing.Foundations

@[expose] public noncomputable section
open MeasureTheory Bornology Filter Set Topology
open scoped Function
namespace Packing

open scoped Pointwise
variable {d : ℕ} {U : Set (X d)} {k : ℝ}

/-- Recover every ordered eigenvalue from the inclusive count at a single threshold. -/
theorem count_iff (hd : 1 ≤ d) (ho : IsOpen U) (hb : IsBounded U) (hne : U.Nonempty)
    (E : ℝ) (j : ℕ) : ((j + 1 : ℕ) : ℝ) ≤ N U E ↔ HeatDomain.eigenvalue U j ≤ E := by
  have hm := HeatDomain.eigenvalue_monotone hd ho hne
  obtain ⟨M,hM⟩ := ((HeatDomain.eigenvalue_atTop hd ho hne hb.measure_lt_top.ne
    ).eventually_gt_atTop E).exists_forall_of_atTop
  let F := {i | HeatDomain.eigenvalue U i ≤ E}
  have hf : F.Finite := (Set.finite_lt_nat M).subset fun i hi =>
    lt_of_not_ge fun h => (not_lt.mpr hi) (hM i h)
  have hc (n : ℕ) : (Iio n).ncard = n := by
    rw [show Iio n = (Finset.range n : Set ℕ) by ext; simp]
    simp
  rw [N, HeatDomain.count, ite_eq_right hne.ne_empty, Nat.cast_le]
  constructor
  · intro hh
    by_contra! he
    have hs : F ⊆ Iio j := fun i hi => lt_of_not_ge fun h =>
      (not_lt.mpr (show HeatDomain.eigenvalue U i ≤ E from hi)) (he.trans_le (hm h))
    exact Nat.not_succ_le_self j (hh.trans ((ncard_le_ncard hs (Set.finite_lt_nat j)).trans_eq (hc j)))
  · intro he
    have hs : Iio (j+1) ⊆ F := fun i hi => (hm (Nat.le_of_lt_succ hi)).trans he
    exact (hc (j+1)).symm.trans_le (ncard_le_ncard hs hf)

theorem deficit_dilate (hd : 1 ≤ d) (ho : IsOpen U) (hb : IsBounded U) (hk : 0 < k)
    (hN : ∀ E : ℝ, N (dilate k U) E = N U (k^2 * E)) {a : ℝ} (ha : 0 < a) :
    deficit (dilate k U) a = deficit U (a*k^2) / k^2 := by
  have hsq := sq_pos_of_pos hk
  have hr : HeatDomain.rieszMean 1 U (a*k^2) =
      k^2 * HeatDomain.rieszMean 1 (dilate k U) a := by
    rcases U.eq_empty_or_nonempty with h|hn
    · simp [h, HeatDomain.rieszMean, dilate]
    have hne : (dilate k U).Nonempty := hn.image _
    have he (j : ℕ) : HeatDomain.eigenvalue U j = k^2 * HeatDomain.eigenvalue (dilate k U) j := by
      have heq (E : ℝ) : HeatDomain.eigenvalue (dilate k U) j ≤ E ↔
          HeatDomain.eigenvalue U j ≤ k^2 * E := by
        rw [← count_iff (U := dilate k U) hd (ho.smul₀ hk.ne') (hb.smul₀ k) hne, hN, count_iff hd ho hb hn]
      refine le_antisymm ((heq _).mp le_rfl) ?_
      refine (le_div_iff₀' hsq).mp ((heq _).mpr ?_)
      rw [mul_div_cancel₀ _ hsq.ne']
    simp only [HeatDomain.rieszMean, ite_eq_right hn.ne_empty, ite_eq_right hne.ne_empty,
      Real.rpow_one, ← tsum_mul_left]
    apply tsum_congr
    intro j
    rw [he, mul_comm a, ← mul_sub, mul_max_of_nonneg _ _ hsq.le, mul_zero]
  have hw : (a*k^2) ^ (1 + (d : ℝ)/2) = a ^ (1 + (d : ℝ)/2) * (k^2*k^d) := by
    rw [Real.mul_rpow ha.le hsq.le, Real.rpow_add hsq, Real.rpow_one]
    congr 2
    rw [← Real.rpow_natCast_mul hk.le, Nat.cast_ofNat, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),
        Real.rpow_natCast]
  rw [deficit, deficit, Boxes.vol_scale U hk, hw, hr, eq_div_iff hsq.ne']
  ring

end Packing
