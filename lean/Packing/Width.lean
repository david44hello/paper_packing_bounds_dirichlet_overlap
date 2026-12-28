-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Packing.Boxes.Geometry
public import Packing.Translation
public import Packing.Cutoff

@[expose] public noncomputable section
open MeasureTheory Bornology Filter Set Topology
open scoped Function
namespace Packing

namespace Boxes
variable {m : ℕ} {U : Set (X (m+1))} {v b : ℝ}

/-- If two points at one height differ by more than the side length, openness
makes this true on an interval, contradicting the almost-everywhere box condition. -/
theorem Stack.separated (h : Stack U v b) :
    ∃ z : X (m+1), ‖z‖ = 2*b ∧ ∀ x ∈ U, x-z ∉ U := by
  obtain ⟨A, D, hU⟩ := h
  obtain ⟨i, hi⟩ := D.least.1
  let w : X m := EuclideanSpace.single i (2*b)
  refine ⟨coord A (0,w), ?_, ?_⟩
  · change ‖A (WithLp.toLp 2 ((0 : ℝ),w))‖ = _
    rw [A.norm_map, WithLp.norm_toLp_snd]
    simp [w, abs_of_pos D.pos]
  · intro x hx hx'
    obtain ⟨⟨s,y⟩, rfl⟩ := (coord A).surjective x
    rw [← map_sub] at hx'
    let W := {t : ℝ | coord A (t,y) ∈ U ∧ coord A (t,y-w) ∈ U}
    have hw : IsOpen W := (hU.op.preimage ((coord A).continuous.comp
      (continuous_id.prodMk continuous_const))).inter (hU.op.preimage
      ((coord A).continuous.comp (continuous_id.prodMk continuous_const)))
    have hw' : W.Nonempty := ⟨s,hx,by simpa using hx'⟩
    obtain ⟨t,hfit,ht⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
      (hw.measure_pos volume hw').ne' (hU.sections.filter_mono (ae_restrict_le (s := W)))
    obtain ⟨p,hp⟩ := ht.2
    have hu := (hp y hfit.1 i).2
    have hl := (hp (y-w) hfit.2 i).1
    rw [hi] at hu
    simp [w] at hl
    linarith [D.pos]

theorem Stack.torsion_le (h : Stack U v b) : torsion U ≤ 16 * b ^ 2 * vol U := by
  obtain ⟨z,hz,hsep⟩ := h.separated
  obtain ⟨A,D,hU⟩ := h
  apply torsion_le_of_mass_le_energy hU.op hU.bd (by have := D.pos; positivity)
  intro u hu
  have hgap := Translation.gap z hsep hu
  rw [hz] at hgap
  convert hgap using 1
  ring

end Boxes
end Packing
