-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Deduce the uniform lower count on the filler at every energy from one half to one.
module
public import Packing.Core

@[expose] public noncomputable section
open MeasureTheory Set
namespace Packing.Filler

variable {d : ℕ} {F : Set (X d)} {E : ℝ}

def density (d : ℕ) (E : ℝ) := L d * E ^ ((d : ℝ) / 2)
def lowerCost (d : ℕ) := 32 * L d * (1 + ((d : ℝ) + 2) / 6)

theorem L_pos (d : ℕ) : 0 < L d := by unfold L Weyl; positivity

theorem loss_nonneg (F : Set (X d)) : 0 ≤ loss F := by
  refine le_csInf ⟨_, 0, (HeatDomain.testFunctions F).zero_mem, rfl⟩ ?_
  rintro _ ⟨v, _, rfl⟩
  exact add_nonneg (integral_nonneg fun _ => sq_nonneg _)
    (mul_nonneg zero_le_one (integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))

/-- Same strict count and input as §3. -/
def strictCount (F : Set (X d)) (E : ℝ) : ℕ :=
  if F = ∅ then 0 else {k | HeatDomain.eigenvalue F k < E}.ncard

/-- Theorem 8.1 on Riesz means, proved in Companion (Drum.StrictCountBound). -/
def H81 : Prop :=
  ∀ {d : ℕ}, 1 ≤ d → ∀ {F : Set (X d)}, (IsOpen F ∧ 0 < volume F ∧ volume F < ⊤) →
    ∀ {k : ℝ}, 0 < k →
      L d * vol F * k ^ d - strictCount F (k ^ 2) ≤
        32 * L d * k ^ d * HeatDomain.loss F (((d : ℝ) + 2 * 1) / (12 * k ^ 2))

private theorem time_bound (F : Set (X d)) {s : ℝ} (hs : 0 ≤ s) :
    HeatDomain.loss F s ≤ (1 + s) * loss F := by
  have hp : 0 < 1 + s := by positivity
  rw [← div_le_iff₀' hp]
  refine le_csInf ⟨_, 0, (HeatDomain.testFunctions F).zero_mem, rfl⟩ ?_
  rintro _ ⟨v, hv, rfl⟩
  apply (div_le_iff₀' hp).mpr
  refine le_trans (csInf_le ?_ (show HeatDomain.cost F s v ∈
    HeatDomain.cost F s '' (HeatDomain.testFunctions F : Set (X d → ℝ)) from ⟨v, hv, rfl⟩)) ?_
  · refine ⟨0, ?_⟩
    rintro _ ⟨u, _, rfl⟩
    exact add_nonneg (integral_nonneg fun _ => sq_nonneg _)
      (mul_nonneg hs (integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))
  · have he : 0 ≤ HeatDomain.energy v :=
      integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hi : 0 ≤ ∫ x in F, (1 - v x) ^ 2 := integral_nonneg fun _ => sq_nonneg _
    unfold HeatDomain.cost
    nlinarith

theorem lower_count (h : H81) (hd : 1 ≤ d) (ho : IsOpen F) (hb : Bornology.IsBounded F)
    (he : 1 / 2 ≤ E) (he' : E ≤ 1) :
    density d E * vol F - N F E ≤ lowerCost d * loss F := by
  have hl := L_pos d
  have hp : 0 < E := by linarith
  have hcost : 0 ≤ lowerCost d := by unfold lowerCost; positivity
  by_cases hem : F = ∅
  · simpa [hem, vol, N, HeatDomain.count] using mul_nonneg hcost (loss_nonneg F)
  have hn := Set.ne_empty_iff_nonempty.mp hem
  have hstrict : (strictCount F E : ℝ) ≤ N F E := by
    rw [strictCount, N, HeatDomain.count, ite_eq_right hem, ite_eq_right hem]
    obtain ⟨n, htop⟩ := ((HeatDomain.eigenvalue_atTop hd ho hn hb.measure_lt_top.ne
      ).eventually_gt_atTop E).exists_forall_of_atTop
    refine Nat.cast_le.mpr (Set.ncard_le_ncard
      (fun k (hk : HeatDomain.eigenvalue F k < E) => hk.le) ?_)
    exact (finite_Iio n).subset fun k (hk : HeatDomain.eigenvalue F k ≤ E) =>
      lt_of_not_ge fun hkn => (htop k hkn).not_ge hk
  have hh := h hd ⟨ho, ho.measure_pos volume hn, hb.measure_lt_top⟩ (Real.sqrt_pos.mpr hp)
  rw [Real.sq_sqrt hp.le, mul_one] at hh
  have hr : (Real.sqrt E) ^ d = E ^ ((d : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hp.le]
    congr 1
    ring
  have hr1 : (Real.sqrt E) ^ d ≤ 1 :=
    pow_le_one₀ (Real.sqrt_nonneg _) (Real.sqrt_le_one.mpr he')
  have ht : ((d : ℝ) + 2) / (12 * E) ≤ ((d : ℝ) + 2) / 6 :=
    div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
  have ht' := (time_bound F (show 0 ≤ ((d : ℝ) + 2) / (12 * E) by positivity)).trans
    (mul_le_mul_of_nonneg_right (add_le_add_right ht 1) (loss_nonneg F))
  calc
    _ ≤ L d * vol F * Real.sqrt E ^ d - strictCount F E := by
      rw [hr, density, mul_right_comm]
      exact sub_le_sub_left hstrict _
    _ ≤ _ := hh.trans ((mul_le_mul_of_nonneg_left ht' (by positivity)).trans (by
      rw [lowerCost, mul_assoc (32 * L d) (1 + _)]
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) hr1)
        (mul_nonneg (by positivity) (loss_nonneg F))))

/-- Bernoulli applied to y/x gives the sharp uniform Lipschitz constant. -/
theorem power_gap {p x y : ℝ} (hp : 1 ≤ p) (hx : 0 < x) (hx' : x ≤ 1)
    (hy : 0 ≤ y) (hxy : y ≤ x) : x ^ p - y ^ p ≤ p * (x - y) := by
  have h := one_add_mul_self_le_rpow_one_add
    (show -1 ≤ y / x - 1 by linarith [div_nonneg hy hx.le]) hp
  rw [add_sub_cancel, Real.div_rpow hy hx.le, le_div_iff₀ (by positivity)] at h
  calc
    _ ≤ x ^ p * (p * (1 - y / x)) := by linarith
    _ ≤ x * (p * (1 - y / x)) :=
      mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_le_one hx.le hx' hp)
        (mul_nonneg (by linarith) (sub_nonneg.mpr ((div_le_one hx).mpr hxy)))
    _ = _ := by field_simp

end Packing.Filler
