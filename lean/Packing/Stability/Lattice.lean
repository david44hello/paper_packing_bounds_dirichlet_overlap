-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Section 3. Counting Fourier lattice points by disjoint metric balls.
module
public import Packing.Stability.Radial

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal Asymptotics
namespace Packing.Stability
open Classical
variable {d : ℕ} {F S : Set (X d)} {M : ℝ} {U : X d → ℝ}

open Packing.Stability.Dyadic
open Metric
namespace Radial
variable {R b u : ℝ} {i : ℕ}

def unitVol (d : ℕ) := vol (ball (0 : X d) 1)

theorem unitVol_pos (d : ℕ) : 0 < unitVol d :=
  ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne

theorem vol_ball (c : X d) {r : ℝ} (hr : 0 < r) :
    vol (ball c r) = r^d * unitVol d := by
  unfold vol unitVol
  rw [Measure.addHaar_ball_of_pos volume c hr, ENNReal.toReal_mul, ENNReal.toReal_ofReal
    (by positivity)]
  simp [vol, X, HeatDomain.Space]

theorem separated (hR : 0 < R) {p s : Lattice d} (h : p ≠ s) :
    R⁻¹ + R⁻¹ ≤ dist (wave R p) (wave R s) := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  rw [dist_eq_norm]
  refine le_trans ?_ (PiLp.norm_apply_le (wave R p - wave R s) i)
  have hi' : (1:ℝ) ≤ |(p i : ℝ) - (s i : ℝ)| := by
    have h' : (1:ℤ) ≤ |p i - s i| := by
      have := abs_pos.mpr (sub_ne_zero.mpr hi)
      omega
    exact_mod_cast h'
  change _ ≤ ‖2 * Real.pi / R * (p i : ℝ) - 2 * Real.pi / R * (s i : ℝ)‖
  rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi / R)]
  refine le_trans ?_ (le_mul_of_one_le_right (by positivity) hi')
  field_simp
  linarith [Real.pi_gt_three]

theorem cover_card (hR : 0 < R) (I : Finset (Lattice d)) (S : Set (X d))
    (hb : Bornology.IsBounded S) (hs : ∀ i ∈ I, ball (wave R i) R⁻¹ ⊆ S) :
    (I.card : ℝ) * unitVol d ≤ vol S * R^d := by
  have hdis : Set.PairwiseDisjoint (I : Set (Lattice d)) (fun i => ball (wave R i) R⁻¹) :=
    fun _ _ _ _ h => ball_disjoint_ball (separated hR h)
  have hsum : (∑ i ∈ I, vol (ball (wave R i) R⁻¹)) ≤ vol S := by
    change (∑ i ∈ I, volume.real (ball (wave R i) R⁻¹)) ≤ volume.real S
    rw [← measureReal_biUnion_finset hdis (fun _ _ => measurableSet_ball)
      (fun _ _ => measure_ball_lt_top.ne)]
    exact measureReal_mono (iUnion₂_subset hs) hb.measure_lt_top.ne
  simp_rw [vol_ball _ (inv_pos.mpr hR)] at hsum
  rw [Finset.sum_const, nsmul_eq_mul, inv_pow] at hsum
  have hh := mul_le_mul_of_nonneg_right hsum (pow_nonneg hR.le d)
  exact le_trans (le_of_eq (by field_simp)) hh

theorem ball_card (hR : 1 ≤ R) (I : Finset (Lattice d)) (c : X d) {r : ℝ} (hr : 0 ≤ r)
    (hi : ∀ p ∈ I, dist (wave R p) c ≤ r) :
    (I.card : ℝ) ≤ (r+1)^d * R^d := by
  have hR' := zero_lt_one.trans_le hR
  have hn : ∀ p ∈ I, ball (wave R p) R⁻¹ ⊆ ball c (r+1) := by
    intro p hp x hx
    have ht := (mem_ball.mp hx).trans_le (inv_le_one_of_one_le₀ hR)
    exact mem_ball.mpr ((dist_triangle x (wave R p) c).trans_lt (by linarith [hi p hp]))
  have h := cover_card hR' I _ isBounded_ball hn
  rw [vol_ball c (by positivity : 0 < r+1)] at h
  apply le_of_mul_le_mul_right _ (unitVol_pos d)
  linarith

theorem power_width {x y : ℝ} (hx : x ≤ 2) (hy : 0 ≤ y) (hxy : y ≤ x) (d : ℕ) :
    x^d - y^d ≤ (d:ℝ) * 4^d * (x-y) := by
  rw [← geom_sum₂_mul]
  refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr hxy)
  have h0 := hy.trans hxy
  refine le_trans (Finset.sum_le_sum (g := fun _ => (4:ℝ)^d) ?_) (by simp)
  intro i hi
  have hi' := (Finset.mem_range.mp hi).le
  have hp : ∀ (z : ℝ) (j : ℕ), 0 ≤ z → z ≤ 2 → j ≤ d → z^j ≤ 2^d :=
    fun z j hz h2 hj => (pow_le_pow_left₀ hz h2 j).trans
      (pow_le_pow_right₀ (by norm_num) hj)
  rw [show (4:ℝ) = 2 * 2 by norm_num,mul_pow]
  exact mul_le_mul (hp x _ h0 hx (by omega)) (hp y _ hy (hxy.trans hx) (by omega))
    (by positivity) (by positivity)


def bandCost (d : ℕ) := 4 * (3:ℝ)^d + 6 * d * (4:ℝ)^d

theorem band_card (hR : 1 ≤ R) (I : Finset (Lattice d)) (hu : R⁻¹ ≤ u)
    (hI : ∀ p ∈ I, deviation (wave R p) < 2*u ∧ deviation (wave R p) < 1) :
    (I.card : ℝ) ≤ bandCost d * R^d * u := by
  have hR' := zero_lt_one.trans_le hR
  have hu' := (inv_pos.mpr hR').trans_le hu
  by_cases h : 1/4 ≤ u
  · have h2 (p) (hp : p ∈ I) : dist (wave R p) 0 ≤ 2 := by
      rw [dist_zero_right]
      have hle : ‖wave R p‖^2 - 1 < 1 := (abs_lt.mp (hI p hp).2).2
      nlinarith
    refine (ball_card hR I 0 (by norm_num : (0:ℝ) ≤ 2) h2).trans ?_
    norm_num
    have hle := mul_le_mul_of_nonneg_left h (show 0 ≤ 3^d * R^d by positivity)
    unfold bandCost
    linarith only [hle, show 0 ≤ (d:ℝ)*4^d * R^d * u by positivity]
  let S := ball (0 : X d) (1+3*u) \ ball 0 (1-3*u)
  have hi : 0 < 1-3*u := by linarith
  have ho : 0 < 1+3*u := by positivity
  have hs (p) (hp : p ∈ I) : ball (wave R p) R⁻¹ ⊆ S := by
    intro x hx
    have hx' := (mem_ball.mp hx).trans_le hu
    have hdist := abs_lt.mp ((abs_norm_sub_norm_le x (wave R p)).trans_lt (by
      simpa [dist_eq_norm] using hx'))
    have hy : - (2*u) < ‖wave R p‖^2-1 ∧ ‖wave R p‖^2-1 < 2*u :=
      abs_lt.mp (hI p hp).1
    have hlow : 1 - 2*u < ‖wave R p‖ := by
      rcases le_total 1 ‖wave R p‖ with h1|h1
      · linarith
      · nlinarith [mul_nonneg (norm_nonneg (wave R p)) (sub_nonneg.mpr h1)]
    simp only [S,Set.mem_sdiff,mem_ball,dist_zero_right,not_lt]
    exact ⟨by nlinarith [sq_nonneg (‖wave R p‖ - 1)], by linarith⟩
  have hvol : vol S = vol (ball (0 : X d) (1+3*u)) - vol (ball (0 : X d) (1-3*u)) :=
    measureReal_sdiff (ball_subset_ball (by linarith)) measurableSet_ball measure_ball_lt_top.ne
  have hh := cover_card hR' I S (isBounded_ball.subset sdiff_subset) hs
  rw [hvol, vol_ball _ ho, vol_ball _ hi, ← sub_mul, mul_right_comm] at hh
  refine (le_of_mul_le_mul_right hh (unitVol_pos d)).trans ?_
  have hw := power_width (show 1+3*u ≤ 2 by linarith) hi.le (by linarith) d
  unfold bandCost
  linarith only [mul_le_mul_of_nonneg_right hw (pow_nonneg hR'.le d),
    show 0 ≤ 3^d * R^d * u by positivity]

end Radial
end Packing.Stability
