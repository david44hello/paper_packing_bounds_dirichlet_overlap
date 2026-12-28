-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Packing.Normalized

@[expose] public noncomputable section
open MeasureTheory Bornology Filter Set Topology
open scoped Function
namespace Packing

open HeatDomain (recovered)
namespace Retained
variable {d m : ℕ} {U S : Set (X d)} {P F : Fin m → Set (X d)} {α ρ k q : ℝ}

theorem loss_unit (ho : IsOpen U) (hb : IsBounded U) (hn : U.Nonempty) (hk : 0 < k) :
    HeatDomain.loss U (1/k^2) / vol U ∈ Icc (0:ℝ) 1 := by
  have hv := vol_pos ho hb hn
  have hs := Stability.loss_ge_zero (dilate k U)
  have hb' := Stability.loss_le_volume (dilate k U)
  rw [loss_ratio_dilate ho hb hk] at hs hb'
  rw [Boxes.vol_scale U hk] at hb'
  exact ⟨div_nonneg (nonneg_of_mul_nonneg_right hs (pow_pos hk d)) hv.le,
    (div_le_one hv).mpr (le_of_mul_le_mul_left hb' (pow_pos hk d))⟩

theorem Z_unit (ho : IsOpen U) (hb : IsBounded U) (hn : U.Nonempty) (hk : 0 < k)
    (hr : 0 ≤ ρ) : relativeLoss U k ρ ∈ Icc (0:ℝ) 1 := by
  rw [relative_loss_eq ho hb hk]
  have ht := loss_unit ho hb hn hk
  constructor
  · exact add_nonneg (le_max_right _ _) (mul_nonneg (le_min zero_le_one hr) ht.1)
  · rcases le_total ρ 1 with h|h
    · rw [min_eq_right h, max_eq_left (sub_nonneg.mpr h)]
      linarith [mul_le_of_le_one_right hr ht.2]
    · rw [min_eq_left h, max_eq_right (sub_nonpos.mpr h), zero_add,one_mul]
      exact ht.2

private lemma lower_aux {x h h' : ℝ} (hx : 0 ≤ x) (he : x - 1 ≤ 3*α)
    (ha : 0 ≤ α) (hh : h ∈ Icc (0:ℝ) 1) (hh' : 4/9*h ≤ h') :
    4/9*(max (1-ρ) 0 + min 1 ρ*h) - 2*(2*α + |x-ρ|) ≤ 1-x*(1-h') := by
  have h0 := hh.1
  have h1 := hh.2
  have hA : x-ρ ≤ |x-ρ| := le_abs_self _
  have hB : ρ-x ≤ |x-ρ| := by simpa using neg_le_abs (x-ρ)
  have hC := abs_nonneg (x-ρ)
  have he' := mul_le_mul_of_nonneg_left hh' hx
  rcases le_total ρ 1 with hρ|hρ
  · rw [max_eq_left (sub_nonneg.mpr hρ),min_eq_right hρ]
    linarith only [hA,hC,ha,hρ,he',mul_le_mul_of_nonneg_right hB h0,
      mul_le_of_le_one_right hC h1]
  · rw [max_eq_right (sub_nonpos.mpr hρ),min_eq_left hρ]
    linarith only [he,ha,hC,hB,he',mul_le_mul_of_nonneg_right hB h0,
      mul_le_of_le_one_right hC h1,mul_le_mul_of_nonneg_right hρ h0]

theorem Family.lower (h : Family U S P F α) (hk : 0 < k) (hq : 0 < q)
    (hqk : q ≤ 3/2*k) (ρ : ℝ) :
    4/9 * relativeLoss U k ρ - 2*(2*α + |fraction m U S-ρ|) ≤
      Stability.z (dilate q (⋃ i, F i)) (dilate q S) := by
  have hv := h.positive
  have hvU := vol_pos h.op h.bd h.ne
  have he := h.scaled hq
  have hq' : 0 < 1/q^2 := by positivity
  have hvol := retained_volume h.copies h.op h.bd h.bounded h.opened h.sub h.pair hq'
  have hrec : recovered (dilate q (⋃ i, F i)) 1 ≤ q^d*((m : ℝ)*recovered U (1/q^2)) := by
    rw [recovered_scale (isOpen_iUnion h.opened) (h.bounded.subset h.un) hq]
    exact mul_le_mul_of_nonneg_left hvol (pow_pos hq d).le
  have hα := (overlap_nonneg P ⊥).trans h.overlap
  rw [relative_loss_eq h.op h.bd hk]
  have hlo := lower_aux (ρ := ρ) (show 0 ≤ fraction m U S by unfold fraction; positivity)
    h.excess hα (loss_unit h.op h.bd h.ne hk)
    (h' := HeatDomain.loss U (1/q^2) / vol U)
    (by rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (compare_loss U hk hq hqk) hvU.le)
  refine hlo.trans ?_
  rw [Stability.z,he.volume_eq,le_div_iff₀ he.positive,Boxes.vol_scale S hq]
  change vol (dilate q (⋃ i, F i)) - loss (dilate q (⋃ i, F i)) ≤
    q^d*((m : ℝ)*(vol U - HeatDomain.loss U (1/q^2))) at hrec
  rw [fraction]
  have heq : (1 - (m:ℝ)*vol U / vol S * (1 - HeatDomain.loss U (1/q^2) / vol U)) *
      (q^d * vol S) = q^d * vol S - q^d*((m:ℝ)*(vol U-HeatDomain.loss U (1/q^2))) := by
    field_simp
  rw [heq]
  linarith

end Retained
end Packing
