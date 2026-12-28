-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Unweighted cardinality bounds for the retained lattice band and its thin shells.
module
public import Packing.Core
public import Packing.Filler.Free
public import Packing.Filler.Radial

@[expose] public noncomputable section
open MeasureTheory Set
namespace Packing.Filler

open Metric

variable {d n : ℕ} {B : Band} {R γ t C r : ℝ}

/-- A bounded band indexed by distinct retained frequencies with the
actual resolvent weights. No lattice point estimates are assumed. -/
structure Sample (B : Band) (d : ℕ) (R γ t C : ℝ) where
  idx : Fin B.size → Lattice d
  inj : Function.Injective idx
  radius : ∀ i, B.radius i = ‖frequency R (idx i)‖
  weight : ∀ i, B.weight i * shiftM R γ t (idx i) = (R ^ d)⁻¹
  retained : ∀ i, -t < excess R (idx i)
  bounded : ∀ i, B.delta i ≤ C

def lowCost (d : ℕ) (C : ℝ) := C + 4 * L d * (C + 3) ^ d + 4 * L d * d * 4 ^ d

theorem lowCost_pos (d : ℕ) (hC : 0 < C) : 0 < lowCost d C := by
  have hl := L_pos d
  unfold lowCost
  positivity

private theorem shell_width (hr : 0 < r) (hr' : r < 1 / 4) (d : ℕ) :
    (1 + 2 * r) ^ d - (1 - 2 * r) ^ d ≤ d * 4 ^ d * (4 * r) := by
  rw [← geom_sum₂_mul, show 1 + 2 * r - (1 - 2 * r) = 4 * r by ring]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply le_trans (Finset.sum_le_sum (g := fun _ => (4 : ℝ) ^ d) ?_)
  · simp
  intro i hi
  have hi' := Finset.mem_range.mp hi
  have hu : ∀ a : ℝ, 0 ≤ a → a ≤ 2 → ∀ k ≤ d, a ^ k ≤ 2 ^ d :=
    fun a ha ha' k hk => (pow_le_pow_left₀ ha ha' _).trans (pow_le_pow_right₀ (by norm_num) hk)
  rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]
  exact mul_le_mul (hu _ (by linarith) (by linarith) _ (by omega))
    (hu _ (by linarith) (by linarith) _ (by omega)) (pow_nonneg (by linarith) _) (by positivity)

private theorem small_shell (hd : 1 ≤ d) (hR : 0 < R) (hr : 0 < r)
    (hr' : r < 1 / 4) (hmesh : Free.mesh d R ≤ r)
    {p : Fin n → Lattice d} (hi : Function.Injective p)
    (hp : ∀ i, |excess R (p i)| ≤ r) :
    (n : ℝ) * (R ^ d)⁻¹ ≤ 4 * L d * d * 4 ^ d * r := by
  let S := closedBall (0 : X d) (1 + 2 * r) \ ball 0 (1 - 2 * r)
  have hs : volume S ≠ ⊤ := measure_ne_top_of_subset sdiff_subset measure_closedBall_lt_top.ne
  have hsub (i) (x : X d) (hx : dist x (frequency R (p i)) ≤ Free.mesh d R) : x ∈ S := by
    have hy : |‖frequency R (p i)‖ ^ 2 - 1| ≤ r := hp i
    have h1 : |‖frequency R (p i)‖ - 1| ≤ r := by
      rw [show ‖frequency R (p i)‖ ^ 2 - 1 =
        (‖frequency R (p i)‖ - 1) * (‖frequency R (p i)‖ + 1) by ring, abs_mul] at hy
      exact (le_mul_of_one_le_right (abs_nonneg _) (by
        rw [abs_of_nonneg (by positivity)]
        linarith [norm_nonneg (frequency R (p i))])).trans hy
    have hx' := abs_le.mp ((abs_norm_sub_norm_le x (frequency R (p i))).trans
      (show ‖x - frequency R (p i)‖ ≤ r by rw [← dist_eq_norm]; exact hx.trans hmesh))
    simp only [S, mem_sdiff, mem_closedBall, mem_ball, dist_zero_right, not_lt]
    constructor <;> linarith [hx'.1, hx'.2, (abs_le.mp h1).1, (abs_le.mp h1).2]
  have hvol : vol S = L d * ((1 + 2 * r) ^ d - (1 - 2 * r) ^ d) * (2 * Real.pi) ^ d := by
    have heq : vol S = vol (closedBall (0 : X d) (1 + 2 * r)) - vol (ball (0 : X d) (1 - 2 * r)) :=
      measureReal_sdiff (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith)))
        measurableSet_ball measure_closedBall_lt_top.ne
    have hb := ball_scale (0 : X d) (by linarith : 0 < 1 - 2 * r) 1
    rw [mul_one, Free.unit_ball hd] at hb
    rw [heq, hb, Free.closed_ball hd (by positivity)]
    ring
  have h := Free.count hR hi hs hsub
  rw [hvol] at h
  have hl := L_pos d
  have hh := mul_le_mul_of_nonneg_right (shell_width hr hr' d)
    (show 0 ≤ L d * (2 * Real.pi) ^ d * R ^ d by positivity)
  rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (show 0 < (2 * Real.pi) ^ d by positivity)
  linarith only [h,hh]

theorem Sample.counts (h : Sample B d R γ t C) (hd : 1 ≤ d) (hC : 0 < C)
    (ht : 0 < t) (ht' : t < 1 / 32) (hR : 0 < R) (hmesh : Free.mesh d R ≤ t) :
    Nonempty (LowBand B d R γ t (lowCost d C)) := by
  classical
  have hl := L_pos d
  have htotal : (∑ _i : Fin B.size, (R ^ d)⁻¹) ≤ L d * (C + 3) ^ d := by
    have hx (i) : ‖frequency R (h.idx i)‖ ≤ C + 2 := by
      rw [← h.radius]
      have hh : |B.radius i ^ 2 - 1| ≤ C := h.bounded i
      nlinarith [(abs_le.mp hh).2]
    have hh := Free.count hR h.inj (S := closedBall 0 (C + 3)) measure_closedBall_lt_top.ne
      (fun i y hy => by
        rw [mem_closedBall, dist_zero_right]
        rw [dist_eq_norm] at hy
        linarith [norm_le_norm_sub_add y (frequency R (h.idx i)), hx i])
    rw [Free.closed_ball hd (by positivity)] at hh
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    apply le_of_mul_le_mul_right _ (show 0 < (2 * Real.pi) ^ d by positivity)
    linarith only [hh]
  have hbase : 0 ≤ L d * (C + 3) ^ d := by positivity
  have hrest : 0 ≤ 4 * L d * d * 4 ^ d := by positivity
  have hc : C ≤ lowCost d C := by unfold lowCost; linarith
  have hc' : 4 * (L d * (C + 3) ^ d) ≤ lowCost d C := by unfold lowCost; linarith
  refine ⟨⟨h.idx, h.inj, h.radius, h.weight, h.retained, fun i => (h.bounded i).trans hc,
    htotal.trans (by linarith), ?_⟩⟩
  intro r hr s hs
  by_cases hr' : r < 1 / 4
  · let p := fun j => h.idx (s.equivFin.symm j)
    have hi : Function.Injective p := h.inj.comp (Subtype.val_injective.comp s.equivFin.symm.injective)
    have hp (i) : |excess R (p i)| ≤ r := by
      unfold p excess
      rw [← h.radius]
      exact hs _ (s.equivFin.symm i).property
    rw [Finset.sum_const, nsmul_eq_mul]
    exact (small_shell hd hR (ht.trans_le hr) hr' (hmesh.trans hr) hi hp).trans
      (mul_le_mul_of_nonneg_right (by unfold lowCost; linarith) (ht.le.trans hr))
  · have h0 := (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
      (f := fun _ => (R ^ d)⁻¹) (fun _ _ _ => by positivity)).trans htotal
    have hh := mul_le_mul_of_nonneg_left (le_of_not_gt hr') (lowCost_pos d hC).le
    exact h0.trans (by linarith)

end Packing.Filler
