-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Packing.Disjoint
public import Packing.CubeGain
public import Packing.Stacks
public import Packing.Chord

@[expose] public noncomputable section
open MeasureTheory Bornology Filter Set Topology
open scoped Function
namespace Packing

variable {d : ℕ}

/-- Theorem 2.1, nested and packing estimates with the same dimensional conventions. -/
def First (d : ℕ) : Prop :=
  (∃ C : ℝ, 0 < C ∧ Shell.TorsionBound d C) ∧ TorsionPacking d

/-- Theorem 4.1, including the choice of direction separately on each piece. -/
def Fourth (d : ℕ) : Prop :=
  (∃ C : ℝ, 0 < C ∧ Shell.ChordBound d C) ∧ ChordPacking d

theorem corollary_7_3 (hd : 2 ≤ d) (h₂ : ∃ C : ℝ, 0 < C ∧ Shell.TorsionBound d C)
    (h₇ : Extraction.Bound d) : Container d := by
  obtain ⟨C,hC,hn⟩ := h₂
  have h1 : 1 ≤ d := by omega
  exact corollary_7_3_of_bounds hd (@count_dilate d h1) (@torsion_dilate d h1)
    (sum_N_disjoint h1) h₇ hC hn

theorem cube_applications (hd : 2 ≤ d) (hR : RigidCounts d) (hT : RigidTorsion d)
    (hB : ChordScaling d) (hF : Filler.Bound d)
    (h₂ : ∃ C : ℝ, 0 < C ∧ Shell.TorsionBound d C)
    (h₄ : ∃ C : ℝ, 0 < C ∧ Shell.ChordBound d C) :
    First d ∧ Fourth d := by
  obtain ⟨ht,hb⟩ := both_packing_bounds hd hR hT hB (sum_N_disjoint (by omega)) hF
  exact ⟨⟨h₂, ht⟩, ⟨h₄,hb⟩⟩

end Packing
