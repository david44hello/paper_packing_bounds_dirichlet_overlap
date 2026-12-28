-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Packing.PackingBounds

@[expose] public noncomputable section
open MeasureTheory Bornology Filter Set Topology
open scoped Function
namespace Packing

namespace Secant
variable {d : ℕ} {U : Set (X d)} {a b : ℝ}

/-- The upper and lower comparisons at order 1 in the paper on Riesz means, version 2, Theorem 3.2.
The energy parameter E here is the square of the frequency there. -/
def Means (d : ℕ) : Prop :=
  ∀ U : Set (X d), IsOpen U → U.Nonempty → volume U ≠ ⊤ → ∀ E : ℝ, 0 < E →
    let T := ((d:ℝ)+2)/(12*E)
    let R := vol U - HeatDomain.rieszMean 1 U E / (Weyl 1 d * E^(1+(d:ℝ)/2))
    HeatDomain.loss U T ≤ R ∧ R ≤ 7 * HeatDomain.loss U T

theorem weyl_one (d : ℕ) : Weyl 1 d = (1+(d:ℝ)/2)⁻¹ * L d := by
  unfold L Weyl
  rw [add_zero, Real.Gamma_one, show 1 + 1 + (d:ℝ)/2 = (1 + (d:ℝ)/2) + 1 by ring,
    Real.Gamma_add_one (by positivity : 1 + (d:ℝ)/2 ≠ 0),
    Real.Gamma_add_one one_ne_zero, Real.Gamma_one]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem ramp (hd : 1 ≤ d) (ho : IsOpen U) (hb : IsBounded U) (hn : U.Nonempty)
    (hab : a ≤ b) :
    N U a * (b-a) ≤ HeatDomain.rieszMean 1 U b - HeatDomain.rieszMean 1 U a := by
  have hs := (HeatDomain.hasSum_riesz hd ho hn hb.measure_lt_top.ne one_pos b).sub
    (HeatDomain.hasSum_riesz hd ho hn hb.measure_lt_top.ne one_pos a)
  have hw (i : ℕ) : i < HeatDomain.count U a → HeatDomain.eigenvalue U i ≤ a :=
    fun hi => (count_iff hd ho hb hn a i).mp (Nat.cast_le.mpr hi)
  refine le_trans ?_ ((hs.summable.sum_le_tsum (Finset.range (HeatDomain.count U a))
    (fun i _ => ?_)).trans_eq hs.tsum_eq)
  · rw [N,← Finset.card_range (HeatDomain.count U a), ← nsmul_eq_mul, ← Finset.sum_const, Finset.card_range]
    apply Finset.sum_le_sum
    intro i hi
    have he := hw i (Finset.mem_range.mp hi)
    simp only [Real.rpow_one, max_eq_left (sub_nonneg.mpr he),
      max_eq_left (sub_nonneg.mpr (he.trans hab)), sub_sub_sub_cancel_right, le_refl]
  · simp only [Real.rpow_one]
    exact sub_nonneg.mpr (max_le_max (sub_le_sub_right hab _) le_rfl)

theorem power (hd : 2 ≤ d) (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1) :
    Weyl 1 d * (b^(1+(d:ℝ)/2)-a^(1+(d:ℝ)/2)) ≤ L d * (b-a)*b := by
  let p := 1+(d:ℝ)/2
  have hp : 1 ≤ p := le_add_of_nonneg_right (by positivity)
  have hbp := ha.trans_le hab
  have h := one_add_mul_self_le_rpow_one_add
    (show -1 ≤ a/b-1 by linarith [div_pos ha hbp]) hp
  rw [show 1+(a/b-1) = a/b by ring,Real.div_rpow ha.le hbp.le] at h
  have h' := (le_div_iff₀ (Real.rpow_pos_of_pos hbp p)).mp h
  have hpow : b^p = b ^ ((d:ℝ)/2)*b := by rw [show p = (d:ℝ)/2+1 by unfold p;ring,
    Real.rpow_add_one hbp.ne']
  rw [hpow] at h'
  have h2 : b^p - a^p ≤ p*((b-a)*b^((d:ℝ)/2)) := by
    rw [hpow]
    field_simp at h'
    linarith
  have hle : b^((d:ℝ)/2) ≤ b := by
    have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
    simpa using Real.rpow_le_rpow_of_exponent_ge hbp hb
      (show (1:ℝ) ≤ (d:ℝ)/2 by linarith)
  rw [weyl_one]
  have hL := L_pos d
  have hpp : 0 < p := zero_lt_one.trans_le hp
  calc
    _ ≤ p⁻¹ * L d * (p*((b-a)*b^((d:ℝ)/2))) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = L d * (b-a) * b^((d:ℝ)/2) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hle (mul_nonneg hL.le (sub_nonneg.mpr hab))

end Secant
end Packing
