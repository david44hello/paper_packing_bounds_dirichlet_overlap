-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Packing.Current
public import Packing.SmoothCutoff
public import Packing.PeriodicChord
public import Packing.FiberChord

@[expose] public noncomputable section
open MeasureTheory Bornology Filter Set Topology
open scoped Function
namespace Packing

namespace Stability
theorem from_uniform_phase {d : ℕ} (hd : 2 ≤ d) (hh : H81)
    {A : ℝ} (hA : 0 < A) (phase : ∀ κ, PhaseCosts d κ A)
    (rep : ∀ κ, ∃ B, Repetition d κ B) (loc : Localization d) : Bound d := by
  obtain ⟨κ,hκ⟩ := SmoothCutoff.choose A hA
  obtain ⟨B,hB⟩ := rep κ
  exact from_phase_and_trials hd hh hA hκ (phase κ) hB loc

end Stability

theorem filler_from_trials {d : ℕ} (hd : 2 ≤ d) (hh : Stability.H81) {A : ℝ}
    (loc : Filler.Section3IMS d Stability.potentialCount A)
    (rep : Filler.Repetition d Stability.potentialCount (Filler.coverCost d A)) : Filler.Bound d :=
  Filler.from_periodic_trials hd hh loc rep PeriodicChord.chordField

end Packing
