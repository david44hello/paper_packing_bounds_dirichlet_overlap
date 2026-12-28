-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Discharge the lower-energy repetition argument of Section 6.
module
public import Packing.Core
public import Packing.LowerTrials.Attain
public import Packing.LowerTrials.Local

@[expose] public noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace Packing.LowerTrials
open Filler

/-- The §6 construction at any nonnegative uniform bound on the potential. -/
theorem repetition_general {d : ℕ} (hd : 1 ≤ d) {B : ℝ} (hB : 0 ≤ B) :
    Filler.Repetition d Stability.potentialCount B :=
  repetition_of hd hB (attainment d) (locality d)

/-- This discharges the repetition argument of Filler.with_shared_inputs
at the cover cost used after the width-b localization. -/
theorem repetition {d : ℕ} (hd : 2 ≤ d) {A : ℝ} :
    Filler.Repetition d Stability.potentialCount (Filler.coverCost d A) := by
  apply repetition_general (by omega)
  exact le_max_of_le_right (div_nonneg (by positivity) ENNReal.toReal_nonneg)

end Packing.LowerTrials
