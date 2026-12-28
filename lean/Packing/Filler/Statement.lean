-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Lightweight public statement of the exterior filler estimate for downstream applications.
module
public import Packing.Core

@[expose] public noncomputable section
open Set
namespace Packing.Filler

/-- Theorem 6.1, with constants uniform over all choices of pieces and directions. -/
def Bound (d : ℕ) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ {m : ℕ} (F S : Set (X d)) (P : Fin m → Set (X d)) (e : Fin m → X d),
      IsOpen F → Bornology.IsBounded F → IsOpen S → Bornology.IsBounded S →
      F ⊆ S → 0 < vol S → pieces F P e →
      ∀ t : ℝ, 0 < t → t < 1 / 32 →
      N F 1 ≤ L d * vol S * (1 - c * t) + C * slow d t * loss S +
        C * t * min (psi d t * torsion F) (chordRate d t * chords P e)

end Packing.Filler
