-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Compute the lattice count bound and its limit with the Weyl constant.
module
public import Packing.Core
public import Packing.Base
public import Packing.ProductLimit.Cells

@[expose] public noncomputable section
open MeasureTheory Bornology Filter Set Topology
open scoped ENNReal
namespace Packing.ProductLimit
open Classical

open Real
variable {r : ℕ}

/-- A closed ball counts ties on the outer sphere. The volume convention
here absorbs π into the radius and 2^r into the volume of a cell. -/
theorem ball_volume (hr : 1 ≤ r) (t : ℝ) :
    volume.real (Metric.closedBall (0 : X r) (t / π)) =
      L r * (max t 0)^r * 2^r := by
  let : NeZero r := ⟨by omega⟩
  have hp := Real.pi_pos
  have hs : Real.sqrt (4 * π) = 2 * Real.sqrt π := by
    rw [Real.sqrt_mul (by norm_num)]
    norm_num
  rw [measureReal_def, EuclideanSpace.volume_closedBall, Fintype.card_fin,
    ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal',
    ENNReal.toReal_ofReal (by positivity), ← zero_div π, max_div_div_right hp.le,
    L, Weyl, add_zero, Real.Gamma_one, add_comm 1 ((r:ℝ)/2),
    Real.rpow_div_two_eq_sqrt _ (by positivity), Real.rpow_natCast, hs, mul_pow, div_pow]
  have hg := Real.Gamma_pos_of_pos (show 0 < (r:ℝ)/2+1 by positivity)
  have he : (Real.sqrt π)^r * (Real.sqrt π)^r = π^r := by
    rw [← mul_pow, Real.mul_self_sqrt hp.le]
  field_simp
  grind

/-- Number of positive orthant lattice points with π times their length ≤ t. -/
def modes (r : ℕ) (t : ℝ) : ℝ := (lattice r (t/π)).card

theorem modes_le (hr : 1 ≤ r) {t : ℝ} (ht : 0 ≤ t) :
    modes r t ≤ L r * t^r := by
  have h := measureReal_mono (μ := volume) (cells_upper r (t/π))
    (Metric.isBounded_closedBall.measure_lt_top.ne)
  rw [cells_volume, ball_volume hr, max_eq_left ht] at h
  exact le_of_mul_le_mul_right h (by positivity)

theorem le_modes (hr : 1 ≤ r) (t : ℝ) :
    L r * (max (t - ‖diagonal r‖ * π) 0)^r ≤ modes r t := by
  have ht : volume (cells r (t/π)) ≠ ⊤ :=
    (Metric.isBounded_closedBall.subset (cells_upper _ _)).measure_lt_top.ne
  have h := measureReal_mono (μ := volume) (cells_lower r (t/π)) ht
  rw [cells_volume,
    show t/π - ‖diagonal r‖ = (t - ‖diagonal r‖ * π) / π by
      rw [sub_div, mul_div_cancel_right₀ _ pi_pos.ne'],
    ball_volume hr] at h
  exact le_of_mul_le_mul_right h (by positivity)

theorem scaled_modes_le (hr : 1 ≤ r) {R p : ℝ} (hR : 0 < R) (hp : 0 ≤ p) :
    modes r (R*p) / R^r ≤ L r * p^r := by
  rw [div_le_iff₀ (by positivity)]
  refine (modes_le hr (mul_nonneg hR.le hp)).trans_eq ?_
  rw [mul_pow]
  ring

theorem modes_limit (hr : 1 ≤ r) {p : ℝ} (hp : 0 ≤ p) :
    Tendsto (fun R : ℝ => modes r (R*p) / R^r) atTop (𝓝 (L r * p^r)) := by
  let c := ‖diagonal r‖ * π
  have ht : Tendsto (fun R : ℝ => c / R) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have h : Tendsto (fun R : ℝ => max (p - c/R) 0) atTop (𝓝 p) := by
    simpa only [sub_zero, max_eq_left hp] using
      ((tendsto_const_nhds (x := p)).sub ht).max (tendsto_const_nhds (x := (0:ℝ)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    ((h.pow r).const_mul (L r)) tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
    have ha := div_le_div_of_nonneg_right (le_modes hr (R*p)) (pow_pos hR r).le
    rw [mul_div_assoc, ← div_pow, ← max_div_div_right hR.le, zero_div,
      sub_div, mul_div_cancel_left₀ _ hR.ne'] at ha
    exact ha
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
    exact scaled_modes_le hr hR hp

end Packing.ProductLimit
