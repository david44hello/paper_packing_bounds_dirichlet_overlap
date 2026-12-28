-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Packing.Core

@[expose] public noncomputable section
open MeasureTheory Filter Topology
namespace Packing

private lemma overlap_power_bounds (n : ℕ) {z : ℝ}
    (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    1 ≤ (1 + z)^n ∧ (1 + z)^n ≤ 1 + (3 : ℝ)^n * z := by
  have hthree : ∀ k : ℕ, (1 : ℝ) ≤ (3 : ℝ)^k := by
    intro k
    induction k with
    | zero => norm_num
    | succ k hk =>
      rw [pow_succ]
      linarith only [hk]
  induction n with
  | zero =>
    constructor
    · norm_num
    · simpa only [pow_zero, one_mul] using
        (show (1 : ℝ) ≤ 1 + z by linarith)
  | succ n ih =>
    constructor
    · have hprod : 0 ≤ (1 + z)^n * z :=
        mul_nonneg (by linarith only [ih.1]) hz
      rw [pow_succ]
      nlinarith only [ih.1, hprod]
    · have hmul := mul_le_mul_of_nonneg_right ih.2
        (show 0 ≤ 1 + z by linarith)
      have hquad : z * z ≤ z := by
        simpa only [mul_one] using
          (mul_le_mul_of_nonneg_left hz1 hz)
      have hquad' := mul_le_mul_of_nonneg_left hquad
        (show 0 ≤ (3 : ℝ)^n by positivity)
      have hlin := mul_le_mul_of_nonneg_right (hthree n) hz
      simp only [pow_succ]
      nlinarith only [hmul, hquad', hlin]

private lemma overlap_zero_limit (d : ℕ) (x y : ℝ)
    (h : ∀ ζ : ℝ, 0 < ζ → ζ < 1/2 → x ≤ (1 + ζ)^d * y) :
    x ≤ y := by
  have hc : ContinuousAt (fun ζ : ℝ => (1 + ζ)^d * y) 0 := by
    fun_prop
  have hl : Tendsto (fun ζ : ℝ => (1 + ζ)^d * y)
      (𝓝[>] (0 : ℝ)) (𝓝 y) := by
    simpa only [add_zero, one_pow, one_mul] using
      (hc.tendsto.mono_left
        (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ)))
  apply ge_of_tendsto hl
  have hpos : Set.Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ) :=
    self_mem_nhdsWithin
  have hhalf : Set.Iio (1 / 2 : ℝ) ∈ 𝓝 (0 : ℝ) :=
    isOpen_Iio.mem_nhds (by norm_num)
  have hhalf' : Set.Iio (1 / 2 : ℝ) ∈ 𝓝[>] (0 : ℝ) :=
    nhdsWithin_le_nhds hhalf
  filter_upwards [hpos, hhalf'] with ζ hζ hζ'
  exact h ζ hζ hζ'

theorem optimize_overlap (d : ℕ) (hd : 2 ≤ d) (A : ℝ) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y α : ℝ, 0 ≤ α → α ≤ 1 → y ≤ 1 →
    (∀ ζ : ℝ, 0 < ζ → ζ < 1/2 →
      x ≤ (1+ζ)^d * y + A * ζ⁻¹ * α ^ (1 / (d : ℝ))) →
    x ≤ y + C * α ^ (1 / (2 * (d : ℝ))) := by
  have hdpos : (0 : ℝ) < (d : ℝ) := by
    have hd' : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hr : 0 < 1 / (d : ℝ) := by positivity
  have hs : 0 < 1 / (2 * (d : ℝ)) := by positivity
  let K : ℝ := (3 : ℝ)^d
  have hK : 0 < K := by
    dsimp [K]
    positivity
  refine ⟨K + 4 * A, by linarith only [hK, hA], ?_⟩
  intro x y α hα hα1 hy h
  rcases eq_or_lt_of_le hα with hzero | hpos
  · subst α
    rw [Real.zero_rpow (ne_of_gt hs), mul_zero, add_zero]
    apply overlap_zero_limit d x y
    intro ζ hζ hζ'
    simpa only [Real.zero_rpow (ne_of_gt hr), mul_zero, add_zero] using
      h ζ hζ hζ'
  · let a : ℝ := α ^ (1 / (2 * (d : ℝ)))
    have ha : 0 < a := by
      dsimp [a]
      exact Real.rpow_pos_of_pos hpos _
    have ha1 : a ≤ 1 := by
      dsimp [a]
      exact Real.rpow_le_one hα hα1 (le_of_lt hs)
    have hzpos : 0 < a / 4 := by positivity
    have hzhalf : a / 4 < (1 : ℝ) / 2 := by
      linarith only [ha1]
    have hz1 : a / 4 ≤ 1 := by
      linarith only [ha1]
    have hpow := overlap_power_bounds d (le_of_lt hzpos) hz1
    have hlinear : (1 + a / 4)^d * y ≤ y + K * (a / 4) := by
      have hmul := mul_le_mul_of_nonneg_left hy
        (sub_nonneg.mpr hpow.1)
      change (1 + a / 4)^d * y ≤ y + (3 : ℝ)^d * (a / 4)
      nlinarith only [hmul, hpow.2]
    have hexp :
        (1 / (2 * (d : ℝ))) * (2 : ℝ) = 1 / (d : ℝ) := by
      field_simp [ne_of_gt hdpos]
    have ha_sq : α ^ (1 / (d : ℝ)) = a ^ 2 := by
      calc
        α ^ (1 / (d : ℝ)) =
            α ^ ((1 / (2 * (d : ℝ))) * (2 : ℝ)) := by rw [hexp]
        _ = (α ^ (1 / (2 * (d : ℝ)))) ^ (2 : ℝ) :=
          Real.rpow_mul hα _ _
        _ = a ^ 2 := by simp only [Real.rpow_two, a]
    have herr :
        A * (a / 4)⁻¹ * α ^ (1 / (d : ℝ)) = 4 * A * a := by
      rw [ha_sq]
      field_simp [ne_of_gt ha]
    have hx := h (a / 4) hzpos hzhalf
    rw [herr] at hx
    have hx' : x ≤ y + K * (a / 4) + 4 * A * a := by
      linarith only [hx, hlinear]
    change x ≤ y + (K + 4 * A) * a
    nlinarith only [hx', mul_nonneg (le_of_lt hK) (le_of_lt ha)]

end Packing
