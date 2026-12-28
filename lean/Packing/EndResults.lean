-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Packing.ProductLimit
public import Packing.ProductHeat
public import Packing.Almost
public import Packing.Boxes

@[expose] public noncomputable section
open MeasureTheory Bornology Filter Set Topology
open scoped Function
namespace Packing

/-- The product geometry and the two limits are supplied by the library. The estimate
uses the lower comparison in Theorem 3.2 of the companion paper on Riesz means. -/
theorem all_frequencies {d : ℕ} (hd : 2 ≤ d) (means : ProductLimit.Means32)
    (stab : Stability.Bound d) (fill : Filler.Bound d) {g : ℝ → ℝ}
    (fk : Extraction.StandardFK d g) (profile : Extraction.Profile g)
    (pair : Extraction.Complementary g) : AlmostPacking d :=
  theorem_9_1 hd (ProductLimit.baseCount means d) (ProductHeat.baseHeat d)
    stab fill fk profile pair

/-- Corollary 9.2. Stacks includes the product, overlap and density conditions.
With one free coordinate it requires the base bound at every positive energy. -/
theorem corollary_9_2 (means : ProductLimit.Means32)
    (stab : ∀ d, 2 ≤ d → Stability.Bound d) (fill : ∀ d, 2 ≤ d → Filler.Bound d)
    {g : ℝ → ℝ} (fk : ∀ d, 2 ≤ d → Extraction.StandardFK d g)
    (profile : Extraction.Profile g) (pair : Extraction.Complementary g)
    (phase : ∀ m : ℕ, 2 ≤ m → ∃ T : Boxes.Hemisphere m, Boxes.A2 T ∧ Boxes.StripLocalization T)
    (motion : ∀ m : ℕ, 2 ≤ m → Boxes.B1 m) : Stacks :=
  corollary_9_2_of_bounds (Boxes.proposition_8_1 phase motion)
    (fun d hd => all_frequencies hd means (stab d hd) (fill d hd) (fk d hd) profile pair)

end Packing
