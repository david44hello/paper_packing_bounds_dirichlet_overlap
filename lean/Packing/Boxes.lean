-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Moving boxes at high frequencies in orthogonal coordinates.
module
public import Packing.Core
public import Packing.Boxes.Scaling
public import Packing.Boxes.Double

@[expose] public noncomputable section
open MeasureTheory Set
namespace Packing.Boxes

/-- Use B1.1 for large vertical changes, the packet comparison for the rest. -/
lemma unit_bound {m : ℕ} (hm : 2 ≤ m) {v : ℝ} (hv : 0 < v)
    {T : Hemisphere m} (h2 : A2 T) (h10 : StripLocalization T) (h1 : B1 m) :
    UnitBound m v := by
  obtain ⟨c,C,hc,hC,hB⟩ := h1
  let Q := (1+C*(2*3^m))/c
  obtain ⟨δ,K,hδ,hsmall⟩ := small_motion (Q := Q) hm hv h2 (h10.cover hm) (unit_tube m)
    (plane_exceptions m hv) (anchors m hv)
  refine ⟨min δ 1,max K 1,lt_min hδ one_pos,lt_max_of_lt_right one_pos,?_⟩
  intro b hb D U A h q hq
  have ha : 0 ≤ axial A U := measureReal_nonneg
  have hH := D.H_pos.le
  by_cases hV : ∀ t : ℝ, |t| ≤ 1 → changeVol U (coord A (t,0)) ≤ Q*axial A U*D.H
  · apply le_trans _ (hsmall ((le_max_left _ _).trans hb) D U A h hV q hq)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_left ..) ha) hH
  push Not at hV
  obtain ⟨t,ht,ht'⟩ := hV
  have hbig := hB U h.op h.bd A _ (transverse h) t ht
  have hmin := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (min_le_right δ 1) ha) hH
  have he : c*(Q*axial A U*D.H) = (1+C*(2*3^m))*axial A U*D.H := by
    unfold Q
    field_simp
  unfold changeVol at ht'
  linarith only [he,hmin,hbig,hq.le_N h.op h.bd h.ne,mul_lt_mul_of_pos_left ht' hc]

/-- Proposition 8.1. The scalar hypotheses use the high-frequency paper, version 2 §A2 including the
finite comparison and packet construction, the pointwise refinements in the
proof of A8.2, strip localization from the proof of A10.2, and B1.1. -/
theorem proposition_8_1
    (phase : ∀ m : ℕ, 2 ≤ m → ∃ T : Hemisphere m, A2 T ∧ StripLocalization T)
    (motion : ∀ m : ℕ, 2 ≤ m → B1 m) : Bound := by
  apply bound_of_unit
  intro m hm v hv
  obtain ⟨T,h2,h10⟩ := phase m hm
  exact unit_bound hm hv h2 h10 (motion m hm)

end Packing.Boxes
