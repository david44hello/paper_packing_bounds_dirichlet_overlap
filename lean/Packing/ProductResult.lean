-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Packing.FiberChord
public import Packing.TensorModes

@[expose] public noncomputable section
open MeasureTheory Bornology Filter Set Topology
open scoped Function
namespace Packing

/-- Theorem 5.1. The Berezin inequality on the bounded open base in orders
at least one follows from the signed comparison in Packing.Companion.Comparison. -/
theorem theorem_5_1 (hb : Product.Berezin) : Product.Bound :=
  FiberChord.theorem_5_1 hb TensorModes.productResolution

end Packing
