-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Both localization theorems using the common geometric covering at arbitrary widths.
module
public import Packing.Core
public import Packing.Exterior.Variable
public import Packing.Exterior.Unit
public import Packing.Exterior.Squares
public import Packing.Geometry.Covering

@[expose] public noncomputable section
namespace Packing.Exterior

/-- Unit-width filling in §3.6 with the incoming potential on F. -/
theorem localization {d : ℕ} (hd : 2 ≤ d) : Stability.Localization d :=
  localization_of_covering (by omega) (Geometry.Block.covering d hd)

/-- Simultaneous localization over every real width at least one, as used in §6. -/
theorem section3IMS {d : ℕ} (hd : 2 ≤ d) :
    ∃ J : ℝ, Filler.Section3IMS d Stability.potentialCount J :=
  section3IMS_of_covering (by omega) (Geometry.Block.covering d hd)

end Packing.Exterior
