-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Packing.Configurations

@[expose] public noncomputable section
open MeasureTheory Bornology Filter Set Topology
open scoped Function
namespace Packing

namespace Shell
/-- The nested estimate in Theorem 2.1. -/
def TorsionBound (d : ℕ) (C : ℝ) : Prop :=
  ∀ {F S : Set (X d)}, IsOpen F → Bornology.IsBounded F →
  IsOpen S → Bornology.IsBounded S → F ⊆ S →
  ∀ {t : ℝ}, 0 < t → t < 1/32 →
    N F 1 ≤ N S (1-t) + deficit S (1-t) / t + C * t * psi d t * torsion F

/-- The nested estimate in Theorem 4.1 for arbitrary directions on the pieces. -/
def ChordBound (d : ℕ) (C : ℝ) : Prop :=
  ∀ {m : ℕ} {F S : Set (X d)} {P : Fin m → Set (X d)} {e : Fin m → X d},
  pieces F P e → IsOpen S → Bornology.IsBounded S → F ⊆ S →
  ∀ {t : ℝ}, 0 < t → t < 1/32 →
    N F 1 ≤ N S (1-t) + deficit S (1-t) / t + C * t * chordRate d t * chords P e

end Shell

namespace Extraction
/-- Theorem 7.1. The same open sets must work simultaneously for all ζ. -/
def Bound (d : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ {m : ℕ} (P : Fin m → Set (X d)) (Λ : AddSubgroup (X d)),
    DiscreteTopology Λ → (∀ i, IsOpen (P i)) → (∀ i, IsBounded (P i)) →
    0 < totVol P → ∀ k : ℝ, 0 < k →
    ∃ F : Fin m → Set (X d), (∀ i, IsOpen (F i)) ∧ (∀ i, F i ⊆ P i) ∧
      Pairwise (Disjoint on fun p : Fin m × Λ => shift (F p.1) p.2) ∧
      ∀ ζ : ℝ, 0 < ζ → ζ < 1 / 2 →
        (∑ i, N (P i) (k ^ 2)) -
          C * ζ⁻¹ * overlap P Λ ^ (1 / (d : ℝ)) * totVol P * k ^ d ≤
        ∑ i, N (F i) ((1 + ζ) ^ 2 * k ^ 2)


end Extraction

end Packing
