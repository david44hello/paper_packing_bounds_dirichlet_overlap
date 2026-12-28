-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Packing.Transport

@[expose] public section
namespace DrumPacking.Paper

/-- Theorem 2.1. In dimension at least two, the nested torsion estimate holds for bounded open sets
F inside S and 0 < t < 1/32. The packing estimate uses a bounded nonempty open tile, disjoint
rigid copies in cubes, their upper density and any positive frequency. -/
theorem theorem_2_1 {d : ℕ} (hd : 2 ≤ d) : First d :=
  Packing.Paper.theorem_2_1 hd

/-- Theorem 3.1. Given RealTransfer, the count estimate holds in dimension at least two for bounded
open sets F inside S with positive enclosing volume. The attractive potential on F is measurable
and lies between zero and a fixed positive bound almost everywhere. The enclosing error drops
out for a cube. The asymptotic criterion concerns zero potential and sequences with negligible
relative enclosing loss. -/
theorem theorem_3_1 {d : ℕ} (hd : 2 ≤ d) (ht : PhaseCosts.Realify.RealTransfer) : Stability.Bound d :=
  Transport.stability (Packing.Paper.theorem_3_1 hd (Transport.transfer ht))

/-- Theorem 4.1. In dimension at least two, the nested chord estimate for 0 < t < 1/32 uses a
bounded open container and a finite disjoint union of bounded open pieces inside it with a unit
direction on each piece. The packing bound uses a bounded nonempty open tile, disjoint rigid
copies in cubes, their upper density, any positive frequency and any unit direction. -/
theorem theorem_4_1 {d : ℕ} (hd : 2 ≤ d) : Fourth d :=
  Packing.Paper.theorem_4_1 hd

/-- Theorem 5.1. At each positive frequency the estimates apply to any nonempty open subset of the
product of a bounded nonempty open base of positive dimension and a cube of dimension at least
two and positive finite side length. The chord estimate uses a finite disjoint decomposition
into bounded open pieces with unit directions in the cube factor. -/
theorem theorem_5_1 : Product.Bound :=
  Packing.Paper.theorem_5_1

/-- Theorem 6.1. In dimension at least two, for 0 < t < 1/32, lower-energy exterior filling gives
the smaller of the torsion and chord costs. The enclosing set is bounded and open with positive
volume. The inner set is a finite disjoint union of bounded open pieces with a unit direction on
each piece. -/
theorem theorem_6_1 {d : ℕ} (hd : 2 ≤ d) : Filler.Bound d :=
  Packing.Paper.theorem_6_1 hd

/-- Theorem 7.1. In dimension at least two, given the three Gaussian inequalities for a common
profile, take a finite family of bounded open sets of positive total volume and a discrete
translation subgroup. At each positive frequency one choice of open subsets has pairwise
disjoint translates and works for every relative frequency increase strictly between zero and
one half. -/
theorem theorem_7_1 {d : ℕ} (hd : 2 ≤ d) {g : ℝ → ℝ}
    (fk : Extraction.StandardFK d g) (profile : Extraction.Profile g)
    (pair : Extraction.Complementary g) : Extraction.Bound d :=
  Packing.Paper.theorem_7_1 hd (Transport.fk fk) (Transport.profile profile) pair

/-- Corollary 7.3. In dimension at least two, given the three Gaussian inequalities for a common
profile, the container estimate applies to a finite family of bounded open sets of positive
total volume inside a bounded open container. The subgroup is trivial, k > 0, 0 < ζ < 1/2 and 0
< t < 1/32. -/
theorem corollary_7_3 {d : ℕ} (hd : 2 ≤ d) {g : ℝ → ℝ}
    (fk : Extraction.StandardFK d g) (profile : Extraction.Profile g)
    (pair : Extraction.Complementary g) : Container d :=
  Packing.Paper.corollary_7_3 hd (Transport.fk fk) (Transport.profile profile) pair

/-- Proposition 8.1. In dimension m + 1 with m at least two, use A2 and StripLocalization for one
common index per m and the translation bound B1. A bounded nonempty open stack must have almost
every section convex and inside a translate of a fixed box and satisfy the positive filling
condition. Positive frequency times the shortest box side must reach a threshold depending only
on dimension and filling. -/
theorem proposition_8_1
    (phase : ∀ m : ℕ, 2 ≤ m → ∃ T : Boxes.Hemisphere m, Boxes.A2 T ∧ Boxes.StripLocalization T)
    (motion : ∀ m : ℕ, 2 ≤ m → Boxes.B1 m) : Boxes.Bound :=
  by
  intro m hm v hv
  obtain ⟨c,K,hc,hK,h⟩ := Packing.Paper.proposition_8_1 (Transport.phase phase) motion m hm v hv
  exact ⟨c,K,hc,hK,fun U b k hs => h U b k (Transport.stack hs)⟩

/-- Theorem 9.1. Given RealTransfer and the three Gaussian inequalities for a common profile, take a
bounded nonempty open tile in dimension at least two and a bounded nonempty open base. At least
one coordinate is free. The common positive side length in the free directions tends to
infinity. Product configurations have limiting copy-volume density counting multiplicity in
[1/2,2] and overlap at most α in [0,1] for collections of positive volume. At frequency k > 0
the base bound through 9k²/4 is required when one coordinate is free. The chord estimate allows
any unit direction. -/
theorem theorem_9_1 {d : ℕ} (hd : 2 ≤ d) (ht : PhaseCosts.Realify.RealTransfer) {g : ℝ → ℝ}
    (fk : Extraction.StandardFK d g) (profile : Extraction.Profile g)
    (pair : Extraction.Complementary g) : AlmostPacking d :=
  by
  obtain ⟨c,C,hc,hC,h⟩ := Packing.Paper.theorem_9_1 hd (Transport.transfer ht) (Transport.fk fk)
    (Transport.profile profile) pair
  refine ⟨c,C,hc,hC,?_⟩
  intro n r U B ρ α hconf k hk hb
  exact h (Transport.config hconf) k hk hb

/-- Corollary 9.2. In dimension m + 1 with m at least two, assume RealTransfer, the Gaussian
inequalities with one common profile across dimensions and the section and translation inputs of
Proposition 8.1. The bounded nonempty open stack satisfies the convex section, fixed translated
box and positive filling conditions of that proposition. The common positive side length in the
free directions tends to infinity. Product configurations have a bounded nonempty open base, at
least one free coordinate, limiting copy-volume density counting multiplicity in [1/2,2]
sufficiently near one from below or higher, and overlap bounded by a sufficiently small α in
[0,1] for collections of positive volume. With one free coordinate the base bound is required at
every positive energy. The saving holds at all positive frequencies. -/
theorem corollary_9_2 (ht : PhaseCosts.Realify.RealTransfer) {g : ℝ → ℝ}
    (fk : ∀ d, 2 ≤ d → Extraction.StandardFK d g) (profile : Extraction.Profile g)
    (pair : Extraction.Complementary g)
    (phase : ∀ m : ℕ, 2 ≤ m → ∃ T : Boxes.Hemisphere m, Boxes.A2 T ∧ Boxes.StripLocalization T)
    (motion : ∀ m : ℕ, 2 ≤ m → Boxes.B1 m) : Stacks :=
  by
  intro m hm v hv
  obtain ⟨c,ε,hc,hε,h⟩ := Packing.Paper.corollary_9_2 (Transport.transfer ht) (fun d hd => Transport.fk (fk d hd))
    (Transport.profile profile) pair (Transport.phase phase) motion m hm v hv
  refine ⟨c,ε,hc,hε,?_⟩
  intro n r U B b ρ α hs hconf
  exact h (Transport.stack hs) (Transport.config hconf)

end DrumPacking.Paper
