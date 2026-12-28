-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Packing.CubeGain
public import Packing.SlowRate
public import Packing.Stability.Statement

@[expose] public noncomputable section
open MeasureTheory Bornology Filter Set Topology
open scoped Function
namespace Packing

namespace Balance
variable {d n : ℕ} {b C c Y D t W H α g : ℝ}

/-- A weighted average cancels the positive base error. -/
lemma absorb (hb : 0 < b) (hC : 0 ≤ C) (hi : Y ≤ 1-b*D) (he : Y ≤ 1-t+C*D) :
    b*t ≤ (b+C)*(1-Y) := by
  linarith only [mul_le_mul_of_nonneg_left hi hC, mul_le_mul_of_nonneg_left he hb.le]

lemma heat (hb : 0 < b) (hH : 0 < H) (ha : 0 ≤ α)
    (hi : Y ≤ 1-b*D) (he : Y ≤ 1-c*g + H*(D+α)) :
    Y ≤ 1 - b*c/(b+H)*g + H*α := by
  have hf := absorb (t := c*g-H*α) hb hH.le hi (by linarith)
  field_simp
  nlinarith only [hf, mul_nonneg (sq_nonneg H) ha]

lemma field (hd : 2 ≤ d) (hb : 0 < b) (hC : 0 < C) (hc : 0 < c)
    (hW : 0 < W) (hg : 0 < g) (hg' : g ≤ 1)
    (hD : 0 ≤ D) (hn : n = 0 → D = 0)
    (hi : Y ≤ 1-b*D)
    (he : Y ≤ 1-c*g + C * W * slow d g * D) :
    Y ≤ 1 - b*c/(b+C*W) * phi d n g := by
  have h0 : 0 ≤ 1-Y := by linarith [mul_nonneg hb.le hD]
  have hsl := slow_ge_one d hd hg hg'
  unfold phi
  split
  · rename_i h
    rw [hn h, mul_zero, add_zero] at he
    have hh : b*c/(b+C*W) ≤ c := by
      rw [div_le_iff₀ (by positivity)]
      linarith [mul_pos hc (mul_pos hC hW)]
    exact he.trans (sub_le_sub_left (mul_le_mul_of_nonneg_right hh hg.le) _)
  · have h1 := absorb hb (show 0 ≤ C*W*slow d g from by have := zero_lt_one.trans_le hsl; positivity)
      hi he
    have h2 := mul_nonneg (mul_nonneg hb.le (sub_nonneg.mpr hsl)) h0
    have h3 := zero_lt_one.trans_le hsl
    field_simp
    linarith only [h1,h2]

def Savings (d n : ℕ) (M B Z : ℝ) : Set ℝ :=
  {phi d n (gain d M), phi d n (chordGain d B), heatGain d Z}

variable {M B Z : ℝ}

lemma savings_nonneg (hd : 2 ≤ d) (hM : 0 ≤ M) (hB : 0 ≤ B) (hz : 0 ≤ Z)
    (h : g ∈ Savings d n M B Z) : 0 ≤ g := by
  have hpos (x : ℝ) (hx : 0 < x ∧ x ≤ 1) : 0 ≤ phi d n x := by
    have := zero_lt_one.trans_le (slow_ge_one d hd hx.1 hx.2)
    unfold phi
    split
    · exact hx.1.le
    · exact div_nonneg hx.1.le this.le
  rcases h with rfl|rfl|h
  · exact hpos _ (gain_ranges _ hM).1
  · exact hpos _ (gain_ranges _ hB).2
  · rw [Set.mem_singleton_iff] at h
    rw [h]
    exact Stability.gain_nonneg _ hz

def Window (d : ℕ) (x y α A : ℝ) : Prop :=
  ∀ ζ : ℝ, 0 < ζ → ζ < 1/2 → x ≤ (1+ζ)^d * y + A * ζ⁻¹ * α ^ (1 / (d:ℝ))

lemma enlarge_error (hd : 2 ≤ d) {ζ x y A : ℝ} (hζ : 0 < ζ) (hζ' : ζ < 1/2)
    (ha : α ∈ Icc (0:ℝ) 1) (hH : 0 < H) (hy : Y ≤ y + H*α)
    (hx : x ≤ (1+ζ)^d * Y + A*ζ⁻¹*α^(1/(d:ℝ))) :
    x ≤ (1+ζ)^d * y + (A+2^d*H)*ζ⁻¹*α^(1/(d:ℝ)) := by
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hpow : α ≤ α^(1/(d:ℝ)) := by
    rcases ha.1.eq_or_lt with h0|hpos
    · rw [← h0]
      exact Real.rpow_nonneg le_rfl _
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hpos ha.2
      (show 1/(d:ℝ) ≤ 1 from (div_le_one (by linarith)).mpr (by linarith))
  have hze : 1 ≤ ζ⁻¹ := one_le_inv₀ hζ |>.mpr (by linarith)
  have hz : (1+ζ)^d ≤ (2:ℝ)^d := by gcongr; linarith
  have hm : (1+ζ)^d * (H*α) ≤ 2^d * (H*(ζ⁻¹*α^(1/(d:ℝ)))) := by
    have h0 := ha.1
    have hu := hpow.trans (le_mul_of_one_le_left (ha.1.trans hpow) hze)
    gcongr
  linarith only [hx, hm, mul_le_mul_of_nonneg_left hy (by positivity : 0 ≤ (1+ζ)^d)]

end Balance
end Packing
