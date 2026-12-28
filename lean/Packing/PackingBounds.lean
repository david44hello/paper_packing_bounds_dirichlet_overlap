-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Packing.Applications
public import Packing.ChordScale
public import Packing.Recovery
public import Packing.Products

@[expose] public noncomputable section
open MeasureTheory Bornology Filter Set Topology
open scoped Function
namespace Packing

/-- The packing clauses of Theorems 2.1 and 4.1 follow from Theorem 6.1. -/
theorem packing_of_filler {d : ℕ} (hd : 2 ≤ d) (hF : Filler.Bound d) :
    TorsionPacking d ∧ ChordPacking d :=
  both_packing_bounds hd (Motion.count d) (Motion.torsion d)
    (@chord_dilate d) (sum_N_disjoint (by omega)) hF

theorem first_and_fourth {d : ℕ} (hd : 2 ≤ d) (hF : Filler.Bound d)
    (h₂ : ∃ C : ℝ, 0 < C ∧ Shell.TorsionBound d C)
    (h₄ : ∃ C : ℝ, 0 < C ∧ Shell.ChordBound d C) :
    First d ∧ Fourth d :=
  cube_applications hd (Motion.count d) (Motion.torsion d) (@chord_dilate d) hF h₂ h₄

end Packing
