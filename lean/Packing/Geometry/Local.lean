-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Packing.Geometry.Oscillation

@[expose] public noncomputable section
open MeasureTheory Bornology Filter Set Topology
open scoped Function
namespace Packing

namespace Geometry
variable {d : ℕ} {S Q : Set (X d)} {u : X d → ℝ} {R : ℝ}

theorem clipped_compact (hu : u ∈ HeatDomain.testFunctions S) : HasCompactSupport (clipped u) :=
  hu.2.1.comp_left (g := fun t : ℝ => 1 - (1-t)^2) (by norm_num)

theorem low_density (ho : IsOpen Q) (hb : IsBounded Q) (hQ : Convex ℝ Q)
    (hv : 0 < vol Q) (hR0 : 0 ≤ R) (hR : ∀ x ∈ Q, ∀ y ∈ Q, ‖x-y‖ ≤ R)
    (hs : IsOpen S) (hsb : IsBounded S) (hu : u ∈ HeatDomain.testFunctions S)
    (hlow : vol (Q ∩ S) ≤ vol Q / 2) :
    vol (Q ∩ S) ≤ 2 * (1 + R*2^d) * ∫ x in Q, density S u x := by
  let A := Q ∩ S
  let B := Q \ S
  let J := ∫ x in Q, density S u x
  have hj : 0 ≤ J := integral_nonneg (density_nonneg S u)
  have hA : A ⊆ Q := inter_subset_left
  have hB : B ⊆ Q := sdiff_subset
  have he : vol B + vol A = vol Q :=
    measureReal_sdiff_add_inter hs.measurableSet hb.measure_lt_top.ne
  have h1 : vol Q / 2 ≤ vol B := by change vol A ≤ _ at hlow; linarith
  have h2 : vol B ≤ vol Q := measureReal_mono hB hb.measure_lt_top.ne
  have hd := density_integrable hs hsb hu
  have hgrad : (∫ x in Q, ‖fderiv ℝ (clipped u) x‖) ≤ J := by
    apply integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
      hd.integrableOn
    exact Eventually.of_forall (derivative_bound hu)
  have her : (∫ x in A, err S u x) ≤ J :=
    (integral_mono (err_integrable hs hsb hu).integrableOn hd.integrableOn
      (err_le S u)).trans (setIntegral_mono_set hd.integrableOn
        (Eventually.of_forall (density_nonneg S u)) (Eventually.of_forall hA))
  have hcl : (∫ x in A, clipped u x) = vol A - ∫ x in A, err S u x := by
    have ha : MeasurableSet A := (ho.inter hs).measurableSet
    calc
      _ = ∫ x in A, ((1:ℝ) - err S u x) :=
        setIntegral_congr_fun ha fun x hx => by rw [err,indicator_of_mem hx.2]; rfl
      _ = _ := by
        rw [integral_sub (integrableOn_const (hb.subset hA).measure_lt_top.ne)
          (err_integrable hs hsb hu).integrableOn, setIntegral_const, smul_eq_mul, mul_one]
        rfl
  have hz : (∫ x in B, clipped u x) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun _ hx => (off hu hx.2).eq_of_nhds
  have hosc := oscillation ho hb hQ hA hB (clipped_diff hu) (clipped_compact hu) hR0 hR
  rw [hz,hcl,mul_zero,sub_zero] at hosc
  have hstep := hosc.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgrad
      (by positivity : (0:ℝ) ≤ 2^d)) hv.le) hR0)
  have herr := (mul_le_mul_of_nonneg_left her (show 0 ≤ vol B from ENNReal.toReal_nonneg)).trans (mul_le_mul_of_nonneg_right h2 hj)
  have hleft := mul_le_mul_of_nonneg_right h1 (show 0 ≤ vol A from ENNReal.toReal_nonneg)
  change vol A ≤ 2*(1+R*2^d)*J
  apply le_of_mul_le_mul_left _ hv
  linarith only [hstep,herr,hleft]

end Geometry
end Packing
