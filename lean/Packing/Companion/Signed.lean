-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Drum.Proofs.Heat
public import Drum.Proofs.UpperTrial
public import Drum.Proofs.CoreDensity
public import Drum.Proofs.Transverse
public import Drum.Proofs.Neumann
public import Drum.Proofs.SpeedFlow

@[expose] public section
namespace Packing.Companion
open Drum

/-- Theorem 3.2 in version 2 of the paper on Riesz means below order one. -/
theorem heat : Drum.HeatComparison :=
  heatComparison_proof sharpMultiplier_proof projectionEstimate_proof upperTrial_proof

/-- Theorem 8.1 of the same paper. The strict count includes multiplicity. -/
theorem strict : Drum.StrictCountBound :=
  strictCountBound_proof (Neumann.freeEnds_of_flow Speed.flow) countFourier_proof countCoreDensity_proof

end Packing.Companion
