-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Isolate the variational comparison required for the recovered volume in section three.
module
public import Packing.Core
public import Packing.Exterior.Covering

@[expose] public noncomputable section
open MeasureTheory Set Metric Filter Topology
open scoped ContDiff ENNReal
namespace Packing.Exterior
open Stability

/-- The multiplicity error in the recovered volume is paid entirely by the collars. -/
def Recovery (d : ℕ) : Prop :=
  ∀ {n : ℕ} {F : Set (X d)} {C Q D G : Fin n → Set (X d)},
    IsOpen F → Bornology.IsBounded F →
    (∀ i, IsOpen (C i)) → Pairwise (fun i j => Disjoint (C i) (C j)) →
    (∀ i, C i ⊆ Q i) → (∀ i, IsOpen (Q i)) → (∀ i, Bornology.IsBounded (Q i)) →
    (∀ i, IsOpen (D i)) → (∀ i, IsOpen (G i)) →
    (∀ i, D i ⊆ F) → (∀ i, D i ∪ G i ⊆ Q i) → (∀ i, Disjoint (D i) (G i)) →
    (∑ i, (vol (D i ∪ G i) - loss (D i ∪ G i))) ≤
      vol F - loss F + (∑ i, vol (G i)) + ∑ i, vol (Q i \ C i)

end Packing.Exterior
