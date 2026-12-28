-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Packing.Core

@[expose] public noncomputable section
open MeasureTheory Filter Topology
namespace Packing

private lemma tent_energy_step_integral {a b w A B : ℝ}
    (haw : a < w) (hwb : w < b) :
    (∫ x in Set.Ioo a b, if x ≤ w then A else B) =
      (w - a) * A + (b - w) * B := by
  classical
  let : IsFiniteMeasure (volume.restrict (Set.Ioo a b)) :=
    ⟨by
      simp only [Measure.restrict_apply_univ, Real.volume_Ioo,
        ENNReal.ofReal_lt_top]⟩
  have hA : Integrable (fun _ : ℝ => A)
      (volume.restrict (Set.Ioo a b)) :=
    integrable_const A
  have hB : Integrable (fun _ : ℝ => B)
      (volume.restrict (Set.Ioo a b)) :=
    integrable_const B
  have hleft : Set.Iic w ∩ Set.Ioo a b = Set.Ioc a w := by
    ext x
    constructor
    · rintro ⟨hxw, hax, hxb⟩
      exact ⟨hax, hxw⟩
    · rintro ⟨hax, hxw⟩
      exact ⟨hxw, hax, lt_of_le_of_lt hxw hwb⟩
  have hright : (Set.Iic w)ᶜ ∩ Set.Ioo a b = Set.Ioo w b := by
    ext x
    constructor
    · rintro ⟨hxw, hax, hxb⟩
      exact ⟨lt_of_not_ge hxw, hxb⟩
    · rintro ⟨hwx, hxb⟩
      exact ⟨not_le_of_gt hwx, lt_trans haw hwx, hxb⟩
  change (∫ x, (Set.Iic w).piecewise
      (fun _ : ℝ => A) (fun _ : ℝ => B) x
      ∂(volume.restrict (Set.Ioo a b))) = _
  rw [integral_piecewise measurableSet_Iic hA.integrableOn hB.integrableOn]
  simp only [integral_const, Measure.real, Measure.restrict_apply_univ,
    Measure.restrict_apply measurableSet_Iic,
    Measure.restrict_apply measurableSet_Iic.compl,
    hleft, hright, Real.volume_Ioc, Real.volume_Ioo,
    ENNReal.toReal_ofReal (sub_nonneg.mpr haw.le),
    ENNReal.toReal_ofReal (sub_nonneg.mpr hwb.le), smul_eq_mul]

theorem tent_energy {a b s : ℝ} (hab : a < b) (hs : 0 < s) :
    (∫ x in Set.Ioo a b, (if x-a ≤ s*(b-a)*(b-x) then (1:ℝ) else -(s*(b-a)))^2) =
      s*(b-a)^2 := by
  have hL : 0 < b - a := sub_pos.mpr hab
  have hq : 0 < 1 + s * (b - a) := by positivity
  let w : ℝ := b - (b - a) / (1 + s * (b - a))
  have hwb : w < b := by
    dsimp [w]
    linarith [div_pos hL hq]
  have hroot : w - a = s * (b - a) * (b - w) := by
    dsimp [w]
    field_simp [ne_of_gt hq]; ring
  have haw : a < w := by
    have hpos : 0 < w - a := by
      rw [hroot]
      exact mul_pos (mul_pos hs hL) (sub_pos.mpr hwb)
    exact sub_pos.mp hpos
  have hcut (x : ℝ) :
      x - a ≤ s * (b - a) * (b - x) ↔ x ≤ w := by
    constructor
    · intro hx
      by_contra hxw
      have hpositive : 0 < (1 + s * (b - a)) * (x - w) :=
        mul_pos hq (sub_pos.mpr (lt_of_not_ge hxw))
      nlinarith only [hx, hroot, hpositive]
    · intro hx
      have hnonpositive : (1 + s * (b - a)) * (x - w) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hq.le (sub_nonpos.mpr hx)
      nlinarith only [hroot, hnonpositive]
  have hfun :
      (fun x : ℝ =>
        (if x - a ≤ s * (b - a) * (b - x) then (1 : ℝ)
          else -(s * (b - a))) ^ 2) =
      (fun x : ℝ =>
        if x ≤ w then (1 : ℝ) else (s * (b - a)) ^ 2) := by
    funext x
    simp only [hcut x]
    split_ifs <;> ring
  rw [hfun, tent_energy_step_integral haw hwb]
  dsimp [w]
  field_simp [ne_of_gt hq]; ring

end Packing
