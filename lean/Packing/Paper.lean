-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Packing.Companion.Results
public import Packing.StabilityResult
public import Packing.Boxes

@[expose] public section
namespace Packing.Paper

/-- Theorem 2.1. In dimension at least two, the nested torsion estimate holds for bounded open sets
F inside S and 0 < t < 1/32. The packing estimate uses a bounded nonempty open tile, disjoint
rigid copies in cubes, their upper density and any positive frequency. -/
theorem theorem_2_1 {d : ℕ} (hd : 2 ≤ d) : First d :=
  Companion.first hd

/-- Theorem 3.1. Given RealTransfer, the count estimate holds in dimension at least two for bounded
open sets F inside S with positive enclosing volume. The attractive potential on F is measurable
and lies between zero and a fixed positive bound almost everywhere. The enclosing error drops
out for a cube. The asymptotic criterion concerns zero potential and sequences with negligible
relative enclosing loss. -/
theorem theorem_3_1 {d : ℕ} (hd : 2 ≤ d) (ht : PhaseCosts.Realify.RealTransfer) :
    Stability.Bound d :=
  Stability.stability hd ht Companion.count

/-- Theorem 4.1. In dimension at least two, the nested chord estimate for 0 < t < 1/32 uses a
bounded open container and a finite disjoint union of bounded open pieces inside it with a unit
direction on each piece. The packing bound uses a bounded nonempty open tile, disjoint rigid
copies in cubes, their upper density, any positive frequency and any unit direction. -/
theorem theorem_4_1 {d : ℕ} (hd : 2 ≤ d) : Fourth d :=
  Companion.fourth hd

/-- Theorem 5.1. At each positive frequency the estimates apply to any nonempty open subset of the
product of a bounded nonempty open base of positive dimension and a cube of dimension at least
two and positive finite side length. The chord estimate uses a finite disjoint decomposition
into bounded open pieces with unit directions in the cube factor. -/
theorem theorem_5_1 : Product.Bound :=
  Companion.fifth

/-- Theorem 7.1. In dimension at least two, given the three Gaussian inequalities for a common
profile, take a finite family of bounded open sets of positive total volume and a discrete
translation subgroup. At each positive frequency one choice of open subsets has pairwise
disjoint translates and works for every relative frequency increase strictly between zero and
one half. -/
theorem theorem_7_1 {d : ℕ} (hd : 2 ≤ d) {g : ℝ → ℝ}
    (fk : Extraction.StandardFK d g) (profile : Extraction.Profile g)
    (pair : Extraction.Complementary g) : Extraction.Bound d :=
  Extraction.theorem_7_1 hd fk profile pair

/-- Corollary 7.3. In dimension at least two, given the three Gaussian inequalities for a common
profile, the container estimate applies to a finite family of bounded open sets of positive
total volume inside a bounded open container. The subgroup is trivial, k > 0, 0 < ζ < 1/2 and 0
< t < 1/32. -/
theorem corollary_7_3 {d : ℕ} (hd : 2 ≤ d) {g : ℝ → ℝ}
    (fk : Extraction.StandardFK d g) (profile : Extraction.Profile g)
    (pair : Extraction.Complementary g) : Container d :=
  container_of_gaussian hd fk profile pair

/-- Proposition 8.1. In dimension m + 1 with m at least two, use A2 and StripLocalization for one
common index per m and the translation bound B1. A bounded nonempty open stack must have almost
every section convex and inside a translate of a fixed box and satisfy the positive filling
condition. Positive frequency times the shortest box side must reach a threshold depending only
on dimension and filling. -/
theorem proposition_8_1
    (phase : ∀ m : ℕ, 2 ≤ m → ∃ T : Boxes.Hemisphere m, Boxes.A2 T ∧ Boxes.StripLocalization T)
    (motion : ∀ m : ℕ, 2 ≤ m → Boxes.B1 m) : Boxes.Bound :=
  Boxes.proposition_8_1 phase motion

end Packing.Paper
