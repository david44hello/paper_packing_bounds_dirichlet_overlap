-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Packing.Paper
public import Packing.LowerTrials

@[expose] public section
namespace Packing.Paper

/-- Theorem 6.1. In dimension at least two, for 0 < t < 1/32, lower-energy exterior filling gives
the smaller of the torsion and chord costs. The enclosing set is bounded and open with positive
volume. The inner set is a finite disjoint union of bounded open pieces with a unit direction on
each piece. -/
theorem theorem_6_1 {d : ℕ} (hd : 2 ≤ d) : Filler.Bound d := by
  obtain ⟨A,hA⟩ := Exterior.section3IMS hd
  exact filler_from_trials hd Companion.count hA (LowerTrials.repetition hd)

/-- Theorem 9.1. Given RealTransfer and the three Gaussian inequalities for a common profile, take a
bounded nonempty open tile in dimension at least two and a bounded nonempty open base. At least
one coordinate is free. Product configurations have limiting density in [1/2,2] and overlap at
most α in [0,1]. At frequency k > 0 the base bound through 9k²/4 is required when one coordinate
is free. The chord estimate allows any unit direction. -/
theorem theorem_9_1 {d : ℕ} (hd : 2 ≤ d) (ht : PhaseCosts.Realify.RealTransfer) {g : ℝ → ℝ}
    (fk : Extraction.StandardFK d g) (profile : Extraction.Profile g)
    (pair : Extraction.Complementary g) : AlmostPacking d :=
  all_frequencies hd Companion.comparison (theorem_3_1 hd ht) (theorem_6_1 hd) fk profile pair

/-- Corollary 9.2. In dimension m + 1 with m at least two, assume RealTransfer, the Gaussian
inequalities with one common profile across dimensions and the section and translation inputs of
Proposition 8.1. The bounded nonempty open stack satisfies the convex section, fixed translated
box and positive filling conditions of that proposition. Product configurations have a bounded
nonempty open base, at least one free coordinate, limiting density in [1/2,2] sufficiently near
one from below or higher, and overlap bounded by a sufficiently small α in [0,1]. With one free
coordinate the base bound is required at every positive energy. The saving holds at all positive
frequencies. -/
theorem corollary_9_2 (ht : PhaseCosts.Realify.RealTransfer) {g : ℝ → ℝ}
    (fk : ∀ d, 2 ≤ d → Extraction.StandardFK d g) (profile : Extraction.Profile g)
    (pair : Extraction.Complementary g)
    (phase : ∀ m : ℕ, 2 ≤ m → ∃ T : Boxes.Hemisphere m, Boxes.A2 T ∧ Boxes.StripLocalization T)
    (motion : ∀ m : ℕ, 2 ≤ m → Boxes.B1 m) : Stacks :=
  corollary_9_2_of_bounds (proposition_8_1 phase motion)
    (fun d hd => theorem_9_1 hd ht (fk d hd) profile pair)

end Packing.Paper
