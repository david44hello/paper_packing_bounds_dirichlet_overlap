-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - The Fourier shell estimates for nested domains in Section 2.
module
public import Packing.Shell.Spectral

@[expose] public noncomputable section
open MeasureTheory Set Module
open scoped InnerProductSpace
namespace Packing.Shell
variable {d : ℕ} {t : ℝ}

open Real Metric

private theorem sqrt_pow {a : ℝ} (ha : 0 ≤ a) :
    (Real.sqrt a)^d = a ^ ((d:ℝ)/2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast ha]
  congr 1
  ring

private theorem unit_volume (hd : 2 ≤ d) :
    volume.real (closedBall (0 : X d) 1) =
      Real.pi^((d:ℝ)/2) / Real.Gamma ((d:ℝ)/2 + 1) := by
  have : NeZero d := ⟨by omega⟩
  have h : 0 < Real.Gamma ((d:ℝ)/2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  rw [measureReal_def, InnerProductSpace.volume_closedBall]
  simp [X, HeatDomain.Space, sqrt_pow Real.pi_pos.le,
    ENNReal.toReal_ofReal (show 0 ≤ Real.pi^((d:ℝ)/2) / Real.Gamma ((d:ℝ)/2+1) by positivity)]

private theorem raw_ramp (hd : 2 ≤ d) (ht : 0 < t) (ht' : t < 1/32) :
    Integrable (@ramp d t) ∧ (∫ q : X d, ramp t q) =
      (1-t)^((d:ℝ)/2 + 1) / ((d:ℝ)/2 + 1) *
      (Real.pi^((d:ℝ)/2) / Real.Gamma ((d:ℝ)/2 + 1)) := by
  have ha : 0 < 1-t := by linarith
  have hi : Integrable (@ramp d t) := by
    have hc : Continuous (@ramp d t) := by unfold ramp; fun_prop
    apply hc.integrable_of_hasCompactSupport
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : X d) 2)
    intro x hx
    simp only [mem_closedBall, dist_zero_right]
    by_contra! he
    exact hx (max_eq_right (show 1-t-‖x‖^2 ≤ 0 by nlinarith))
  refine ⟨hi, ?_⟩
  have hh : (∫ q : X d, ramp t q) =
      ∫ y in Ioc (0:ℝ) (1-t), (1-t-y)^((d:ℝ)/2) * volume.real (closedBall (0 : X d) 1) := by
    rw [hi.integral_eq_integral_Ioc_meas_le (M := 1-t)
      (Filter.Eventually.of_forall fun q => le_max_right _ _)
      (Filter.Eventually.of_forall fun q => max_le (by nlinarith [sq_nonneg ‖q‖]) ha.le)]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro y hy
    have hyf := sub_nonneg.mpr hy.2
    have he : {q : X d | y ≤ ramp t q} = closedBall 0 (Real.sqrt (1-t-y)) := by
      ext q
      simp only [mem_ofPred_eq, ramp, le_max_iff, not_le.mpr hy.1, or_false, mem_closedBall,
        dist_zero_right, Real.le_sqrt (norm_nonneg _) hyf]
      constructor <;> intro h <;> linarith
    dsimp only
    rw [he, Measure.addHaar_real_closedBall' _ _ (Real.sqrt_nonneg _)]
    simp only [X, HeatDomain.Space, finrank_euclideanSpace_fin, sqrt_pow hyf]
  rw [hh, integral_mul_const, unit_volume hd, ← intervalIntegral.integral_of_le ha.le,
    intervalIntegral.integral_comp_sub_left (fun x : ℝ => x ^ ((d:ℝ)/2)), sub_self, sub_zero,
    integral_rpow (Or.inl (show -1 < (d:ℝ)/2 by linarith [Nat.cast_nonneg (α := ℝ) d])),
    Real.zero_rpow (by positivity : (d:ℝ)/2 + 1 ≠ 0), sub_zero]

/-- Evaluation of the plane wave integral, including the angular Fourier convention. -/
theorem ramp_integral (hd : 2 ≤ d) : RampIntegral d := by
  intro t ht ht'
  obtain ⟨hi, he⟩ := raw_ramp hd ht ht'
  refine ⟨hi, ?_⟩
  have hγ : 0 < Real.Gamma ((d:ℝ)/2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hx : ((2:ℝ)*Real.pi)^(-(d:ℝ)) * Real.pi^((d:ℝ)/2) =
      ((4*Real.pi)^((d:ℝ)/2))⁻¹ := by
    rw [Real.rpow_neg (by positivity), inv_mul_eq_div, div_eq_iff (by positivity),
      ← div_eq_inv_mul, eq_div_iff (by positivity), ← Real.mul_rpow (by positivity) (by positivity),
      show Real.pi * (4 * Real.pi) = (2 * Real.pi)^2 by ring, ← Real.rpow_natCast_mul (by positivity)]
    congr 1
    push_cast
    ring
  rw [he, Weyl, show 1 + 1 + (d:ℝ)/2 = (d:ℝ)/2 + 1 + 1 by ring,
    Real.Gamma_add_one (by positivity : (d:ℝ)/2 + 1 ≠ 0),
    Real.Gamma_add_one (by norm_num : (1:ℝ) ≠ 0), Real.Gamma_one,
    show 1 + (d:ℝ)/2 = (d:ℝ)/2 + 1 by ring]
  calc
    _ = ((2*Real.pi)^(-(d:ℝ)) * Real.pi^((d:ℝ)/2)) *
      ((1-t)^((d:ℝ)/2+1) / (((d:ℝ)/2 + 1) * Real.Gamma ((d:ℝ)/2 + 1))) := by
        simp only [div_eq_mul_inv, mul_inv_rev]
        ring
    _ = _ := by rw [hx]; simp only [div_eq_mul_inv, mul_inv_rev]; ring

end Packing.Shell
