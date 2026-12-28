-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Packing.Products

@[expose] public noncomputable section
open MeasureTheory Bornology Filter Set Topology
open scoped Function
namespace Packing

/-- The normalized base resolvent deficit in Theorem 9.1. -/
def baseDeficit {n : ℕ} (B : Set (X n)) (q : ℝ) : ℝ :=
  if n = 0 then 0 else HeatDomain.loss B (((n:ℝ)+2)/(12*q^2)) / vol B

def BaseCount (d : ℕ) : Prop :=
  ∃ b : ℝ, 0 < b ∧ ∀ {n r : ℕ} (h : n+r=d), 1 ≤ r →
    ∀ B : Set (X n), IsOpen B → IsBounded B → B.Nonempty →
    ∀ q : ℝ, 0 < q → (r=1 → ∀ E : ℝ, 0 < E → E ≤ q^2 → polyaAt B E) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℝ in atTop,
      N (boxIn h B R) (q^2) / (L d * (q^d * vol (boxIn h B R))) ≤
        1 - b * baseDeficit B q + ε

def BaseHeat (d : ℕ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ {n r : ℕ} (h : n+r=d), 1 ≤ r →
    ∀ B : Set (X n), IsOpen B → IsBounded B → B.Nonempty →
    ∀ q : ℝ, 0 < q → ∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℝ in atTop,
      loss (dilate q (boxIn h B R)) / vol (dilate q (boxIn h B R)) ≤
        K * baseDeficit B q + ε
end Packing
