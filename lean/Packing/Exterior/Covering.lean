-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Packing.Core
public import Packing.Stability.Statement
public import Packing.Filler.Cover

@[expose] public noncomputable section
open MeasureTheory Set Metric
open scoped Function
namespace Packing.Exterior

/-- Geometric input to both localizations. The original open cubes C may be
any disjoint open cores with the stated clearance in their enlarged cubes Q.
No grid condition. Thickened collars are used for the support estimate in §6. -/
structure Cubes {d n : ℕ} (S : Set (X d)) (K b : ℝ)
    (C Q : Fin n → Set (X d)) : Prop where
  core : ∀ i, IsOpen (C i)
  disjoint : Pairwise (Disjoint on C)
  cube : ∀ i, Stability.IsCube (Q i)
  op : ∀ i, IsOpen (Q i)
  bounded : ∀ i, Bornology.IsBounded (Q i)
  positive : ∀ i, 0 < vol (Q i)
  subset : ∀ i, C i ⊆ Q i
  depth : ∀ i, thickening b (C i) ⊆ Q i
  enlarged : Filler.Multiplicity (fun i => thickening (b / 4) (Q i)) K
  total : (∑ i, vol (Q i)) ≤ K * vol S
  omitted : vol (S \ ⋃ i, C i) ≤ K * b * loss S
  collars : (∑ i, vol (Q i \ C i)) ≤ K * b * loss S
  thick : (∑ i, vol (thickening (b / 4) (Q i \ C i))) ≤ K * b * loss S

def Covering (d : ℕ) : Prop :=
  ∃ K : ℝ, 1 ≤ K ∧ ∀ {S : Set (X d)}, IsOpen S → Bornology.IsBounded S →
    0 < vol S → ∀ b : ℝ, 1 ≤ b →
    ∃ n : ℕ, ∃ C Q : Fin n → Set (X d), Cubes S K b C Q

end Packing.Exterior
