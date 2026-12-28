-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Packing.Transfer
public import Packing.Extraction

@[expose] public noncomputable section
open MeasureTheory Bornology Filter Set Topology
open scoped Function
namespace Packing

/-- Theorem 9.1, with the two product limits, Theorems 3.1 and 6.1, and the
three external Gaussian inputs used in Theorem 7.1. -/
theorem theorem_9_1 {d : ℕ} (hd : 2 ≤ d) (count : BaseCount d) (heat : BaseHeat d)
    (stab : Stability.Bound d) (fill : Filler.Bound d) {g : ℝ → ℝ}
    (fk : Extraction.StandardFK d g) (profile : Extraction.Profile g)
    (pair : Extraction.Complementary g) : AlmostPacking d :=
  Balance.of_transfer hd (Retained.transfer hd count heat stab fill
    (Extraction.theorem_7_1 hd fk profile pair))

end Packing
