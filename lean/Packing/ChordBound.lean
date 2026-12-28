-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Packing.Pairing
public import Packing.BallEstimate
public import Packing.DirectChord

@[expose] public noncomputable section
open MeasureTheory Bornology Filter Set Topology
open scoped Function
namespace Packing

/-- A triangular cutoff on each interval has equal endpoint values. Its slope and
the discarded field have squared integrals controlled by the chord integral. -/
theorem chord_fields {d : ℕ} (hd : 2 ≤ d) : ∃ C : ℝ, 0 < C ∧ Shell.ChordFieldInputs d C := by
  obtain ⟨C,hC,hg⟩ := Lines.growth hd
  refine ⟨C,hC,?_⟩
  intro m F P e hp
  have hb : 0 ≤ chords P e := Finset.sum_nonneg fun i _ => chord_nonneg _ _
  obtain ⟨hi,hl,hball⟩ := hg _ _ hb (Lines.split_field hp)
  exact ⟨_,hi,hl,Shell.unitDivergence_of_real (Lines.unit hp),hball⟩

theorem chord_nested {d : ℕ} (hd : 2 ≤ d) : ∃ C : ℝ, 0 < C ∧ Shell.ChordBound d C :=
  Shell.exists_chord_bound_of_fields hd (chord_fields hd)

/-- Both conclusions of Theorem 4.1, using the same order-one mean comparison as Theorem 2.1. -/
theorem chord_estimates {d : ℕ} (hd : 2 ≤ d) (h : Secant.Means d) : Fourth d :=
  theorem_4_1 hd h (chord_fields hd)

end Packing
