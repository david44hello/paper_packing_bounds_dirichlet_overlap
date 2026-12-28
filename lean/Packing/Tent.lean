-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Packing.Coefficients
public import Packing.TentEnergy
public import Packing.TentParts
public import Packing.TentRemainder
public import Packing.LinearParts

@[expose] public noncomputable section
open MeasureTheory Bornology Filter Set Topology
open scoped Function
namespace Packing

namespace Lines
variable {d : ℕ} {U : Set (X d)} {e x : X d} {s t : ℝ}

theorem full_along (ho : IsOpen U) (hb : IsBounded U) (he : ‖e‖ = 1)
    (ht : t ∈ fiber U e x) : full U e (x+t • e) = t-left U e x := by
  rw [full,(endpoints_along ho hb he ht).1,neg_sub]

theorem cut_along (ho : IsOpen U) (hb : IsBounded U) (he : ‖e‖ = 1)
    (ht : t ∈ fiber U e x) (s : ℝ) :
    cut U e s (x+t • e) =
      min (t-left U e x) (s*(right U e x-left U e x)*(right U e x-t)) := by
  rw [cut,full_along ho hb he ht, (endpoints_along ho hb he ht).2, length_along ho hb he ht,
    length_eq ho hb he (base ht)]

theorem slope_along (ho : IsOpen U) (hb : IsBounded U) (he : ‖e‖ = 1)
    (ht : t ∈ fiber U e x) (s : ℝ) :
    slope U e s (x+t • e) =
      if t-left U e x ≤ s*(right U e x-left U e x)*(right U e x-t) then (1:ℝ)
      else -(s*(right U e x-left U e x)) := by
  rw [slope, full_along ho hb he ht, (endpoints_along ho hb he ht).2,
    length_along ho hb he ht, length_eq ho hb he (base ht)]

theorem slope_sq (ho : IsOpen U) (hb : IsBounded U) (he : ‖e‖ = 1) (hs : 0 < s) :
    (∫ x in U, (slope U e s x)^2) = s*chord U e := by
  have h := (slope_control ho hb he hs).sq
  rw [chord_average ho hb he h.meas (h.integrable ho hb), chord, ← integral_const_mul]
  apply setIntegral_congr_fun ho.measurableSet
  intro x hx
  have hw := endpoints ho hb he hx
  have hl := length_pos ho hb he hx
  have hh : (∫ t in fiber U e x, (slope U e s (x+t • e))^2) =
      s * (chordLength U e x)^2 := by
    rw [length_eq ho hb he hx,← tent_energy (hw.1.trans hw.2) hs,← fiber_eq ho hb he]
    exact setIntegral_congr_fun (fiber_open ho e x).measurableSet fun t ht =>
      congrArg (fun y : ℝ => y^2) (slope_along ho hb he ht s)
  dsimp only
  rw [hh,smul_eq_mul]
  field_simp

theorem remainder_sq (ho : IsOpen U) (hb : IsBounded U) (he : ‖e‖ = 1) (hs : 0 < s) :
    (∫ x in U, (full U e x - cut U e s x)^2) ≤ chord U e / s := by
  have h := ((full_control ho hb he).sub (cut_control ho hb he hs)).sq
  have h0 := chord_average ho hb he h.meas (h.integrable ho hb)
  have hi : IntegrableOn (fun x => chordLength U e x / s) U :=
    (integrableOn_chordLength ho hb he).div_const s
  have hp (x) (hx : x ∈ U) : 0 ≤ (chordLength U e x)⁻¹ •
      (∫ t in fiber U e x, (full U e (x+t • e)-cut U e s (x+t • e))^2) :=
    smul_nonneg (inv_nonneg.mpr (length_pos ho hb he hx).le) (integral_nonneg fun _ => sq_nonneg _)
  have hh (x) (hx : x ∈ U) : (chordLength U e x)⁻¹ •
      (∫ t in fiber U e x, (full U e (x+t • e)-cut U e s (x+t • e))^2) ≤ chordLength U e x / s := by
    have hw := endpoints ho hb he hx
    have hl := length_pos ho hb he hx
    have heq : (∫ t in fiber U e x, (full U e (x+t • e)-cut U e s (x+t • e))^2) ≤
        chordLength U e x ^ 2 / s := by
      rw [length_eq ho hb he hx]
      have ht := tent_remainder (hw.1.trans hw.2) hs
      rw [← fiber_eq ho hb he] at ht
      refine le_trans (le_of_eq ?_) ht
      exact setIntegral_congr_fun (fiber_open ho e x).measurableSet fun t h =>
        by rw [full_along ho hb he h,cut_along ho hb he h]
    rw [smul_eq_mul, inv_mul_le_iff₀ hl]
    exact heq.trans_eq (by ring)
  rw [h0, chord, ← integral_div]
  apply integral_mono_of_nonneg
  · exact (ae_restrict_mem ho.measurableSet).mono hp
  · exact hi
  · exact (ae_restrict_mem ho.measurableSet).mono hh

end Lines
end Packing
