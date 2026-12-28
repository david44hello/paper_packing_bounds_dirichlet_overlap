-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Packing.Core

@[expose] public noncomputable section
open MeasureTheory Filter Topology
namespace Packing

private theorem heat_rate_log_lower {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    1 ≤ Real.log (Real.exp 1 / t) := by
  have hlog : Real.log t ≤ 0 := by
    simpa only [Real.log_one] using Real.log_le_log ht ht1
  rw [Real.log_div (ne_of_gt (Real.exp_pos 1)) (ne_of_gt ht), Real.log_exp]
  linarith

private theorem heat_rate_nonneg (d : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ heatGain d t := by
  unfold heatGain
  split_ifs <;> positivity

private theorem heat_rate_upper (d : ℕ) {t : ℝ}
    (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    heatGain d t ≤ t := by
  by_cases ht0 : t = 0
  · subst t
    simp [heatGain]
  have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
  unfold heatGain
  split_ifs
  · simpa only [pow_two, mul_one] using
      mul_le_mul_of_nonneg_left ht1 ht
  · have hlog := heat_rate_log_lower htpos ht1
    have hpow : (1 : ℝ) ≤ Real.log (Real.exp 1 / t) ^ 4 := by
      calc
        (1 : ℝ) = (1 : ℝ) ^ 4 := by norm_num
        _ ≤ Real.log (Real.exp 1 / t) ^ 4 := by
          gcongr
    have hpowpos : 0 < Real.log (Real.exp 1 / t) ^ 4 :=
      lt_of_lt_of_le zero_lt_one hpow
    apply (div_le_iff₀ hpowpos).2
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hpow ht

private theorem heat_rate_comparison (d : ℕ) {z u : ℝ}
    (hz : 0 < z) (hz1 : z ≤ 1)
    (hu : 0 < u) (hu1 : u ≤ 1) (hzu : z ≤ 9 * u) :
    (1 / 90000 : ℝ) * heatGain d z ≤ heatGain d u := by
  by_cases hd2 : d = 2
  · simp only [heatGain, ite_eq_left hd2]
    have hs : z ^ 2 ≤ (9 * u) ^ 2 := by
      gcongr
    nlinarith only [hs, sq_nonneg u]
  · have hLz := heat_rate_log_lower hz hz1
    have hLu := heat_rate_log_lower hu hu1
    have hLzpos : 0 < Real.log (Real.exp 1 / z) :=
      lt_of_lt_of_le zero_lt_one hLz
    have hLupos : 0 < Real.log (Real.exp 1 / u) :=
      lt_of_lt_of_le zero_lt_one hLu
    have hexp : 0 < Real.exp 1 := Real.exp_pos 1
    have hratio : Real.exp 1 / u ≤ 9 * (Real.exp 1 / z) := by
      calc
        Real.exp 1 / u ≤ (9 * Real.exp 1) / z := by
          apply (div_le_div_iff₀ hu hz).2
          calc
            Real.exp 1 * z ≤ Real.exp 1 * (9 * u) :=
              mul_le_mul_of_nonneg_left hzu (le_of_lt hexp)
            _ = (9 * Real.exp 1) * u := by ring
        _ = 9 * (Real.exp 1 / z) := by ring
    have hlog :
        Real.log (Real.exp 1 / u) ≤
          Real.log (9 : ℝ) + Real.log (Real.exp 1 / z) := by
      calc
        Real.log (Real.exp 1 / u) ≤
            Real.log (9 * (Real.exp 1 / z)) :=
          Real.log_le_log (div_pos hexp hu) hratio
        _ = Real.log (9 : ℝ) + Real.log (Real.exp 1 / z) :=
          Real.log_mul (by norm_num : (9 : ℝ) ≠ 0)
            (ne_of_gt (div_pos hexp hz))
    have hlog9 : Real.log (9 : ℝ) ≤ 9 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 9)
      linarith only [h]
    have hcomp :
        Real.log (Real.exp 1 / u) ≤ 10 * Real.log (Real.exp 1 / z) := by
      linarith only [hlog, hlog9, hLz]
    have hpow :
        Real.log (Real.exp 1 / u) ^ 4 ≤
          10000 * Real.log (Real.exp 1 / z) ^ 4 := by
      calc
        Real.log (Real.exp 1 / u) ^ 4 ≤
            (10 * Real.log (Real.exp 1 / z)) ^ 4 := by
          gcongr
        _ = 10000 * Real.log (Real.exp 1 / z) ^ 4 := by ring
    have hmul₁ := mul_le_mul_of_nonneg_left hpow (le_of_lt hz)
    have hmul₂ := mul_le_mul_of_nonneg_right hzu
      (by positivity : 0 ≤ Real.log (Real.exp 1 / z) ^ 4)
    have hcross :
        z * Real.log (Real.exp 1 / u) ^ 4 ≤
          u * (90000 * Real.log (Real.exp 1 / z) ^ 4) := by
      nlinarith only [hmul₁, hmul₂]
    simp only [heatGain, ite_eq_right hd2]
    calc
      (1 / 90000 : ℝ) * (z / Real.log (Real.exp 1 / z) ^ 4) =
          z / (90000 * Real.log (Real.exp 1 / z) ^ 4) := by
        field_simp [ne_of_gt hLzpos]
      _ ≤ u / Real.log (Real.exp 1 / u) ^ 4 :=
        (div_le_div_iff₀
          (by positivity :
            0 < (90000 : ℝ) * Real.log (Real.exp 1 / z) ^ 4)
          (by positivity : 0 < Real.log (Real.exp 1 / u) ^ 4)).2 hcross

theorem heat_rate_scale (d : ℕ) (_hd : 2 ≤ d) :
    ∃ c : ℝ, 0 < c ∧ ∀ z u α : ℝ, 0 ≤ z → z ≤ 1 → 0 ≤ u → u ≤ 1 →
      0 ≤ α → 4 / 9 * z - 2 * α ≤ u → c * heatGain d z ≤ heatGain d u + 10 * α := by
  refine ⟨(1 / 90000 : ℝ), by norm_num, ?_⟩
  intro z u α hz hz1 hu hu1 hα hrel
  by_cases ha : z / 9 ≤ α
  · have hupper := heat_rate_upper d hz hz1
    have hnonneg := heat_rate_nonneg d hu
    nlinarith only [hupper, hnonneg, ha, hα]
  · have ha' : α < z / 9 := lt_of_not_ge ha
    have hzpos : 0 < z := by
      linarith only [ha', hα]
    have hzu : z ≤ 9 * u := by
      linarith only [ha', hrel, hz]
    have hupos : 0 < u := by
      linarith only [hzu, hzpos]
    have hcomp := heat_rate_comparison d hzpos hz1 hupos hu1 hzu
    linarith only [hcomp, hα]

end Packing
