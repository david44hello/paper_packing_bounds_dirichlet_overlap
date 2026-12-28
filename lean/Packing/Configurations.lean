-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Packing.Core

@[expose] public noncomputable section
open MeasureTheory Bornology Filter Set Topology
open scoped Function
namespace Packing

variable {d n r m : ℕ}

def copies (U S : Set (X d)) (P : Fin m → Set (X d)) : Prop :=
  ∀ i, P i ⊆ S ∧ ∃ f : X d ≃ᵢ X d, P i = f '' U

/-- Each side length may use its own collection, including the empty collection. -/
def cubeDensity (U : Set (X d)) (ρ : ℝ) : Prop :=
  ∃ m : ℝ → ℕ, (∀ R : ℝ, 0 < R → ∃ P : Fin (m R) → Set (X d),
    copies U (cube d R) P ∧ Pairwise (Disjoint on P)) ∧
    ρ = limsup (fun R : ℝ => (m R : ℝ) * vol U / R^d) atTop

def ratio (U : Set (X d)) (k ρ : ℝ) := ρ * N U (k^2) / (L d * k^d * vol U)
def torsionArg (U : Set (X d)) (k : ℝ) := k ^ 2 * torsion U / vol U
def chordArg (U : Set (X d)) (k : ℝ) (e : X d) := k * chord U e / vol U

def TorsionPacking (d : ℕ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (U : Set (X d)), IsOpen U → IsBounded U → U.Nonempty →
    ∀ ρ : ℝ, cubeDensity U ρ → ∀ k : ℝ, 0 < k →
      ratio U k ρ ≤ 1 - c * gain d (torsionArg U k)

def ChordPacking (d : ℕ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (U : Set (X d)), IsOpen U → IsBounded U → U.Nonempty →
    ∀ ρ : ℝ, cubeDensity U ρ → ∀ k : ℝ, 0 < k → ∀ e : X d, ‖e‖ = 1 →
      ratio U k ρ ≤ 1 - c * chordGain d (chordArg U k e)

/-- Keep the dimension identity explicit to allow different base dimensions for the same U. -/
def boxIn (h : n + r = d) (B : Set (X n)) (R : ℝ) : Set (X d) :=
  h ▸ productBox B r R

/-- An empty collection imposes no overlap test. Positive limiting density
forces positive total volume eventually, as used in the transfer proof. -/
def productDensity (U : Set (X d)) (B : Set (X n)) (r : ℕ) (ρ α : ℝ) : Prop :=
  ∃ (h : n + r = d) (R : ℕ → ℝ) (m : ℕ → ℕ),
    (∀ j, 0 < R j) ∧ Tendsto R atTop atTop ∧
    (∀ j, ∃ P : Fin (m j) → Set (X d),
       copies U (boxIn h B (R j)) P ∧ (0 < totVol P → overlap P ⊥ ≤ α)) ∧
    Tendsto (fun j => (m j : ℝ) * vol U / (R j ^ r * vol B)) atTop (𝓝 ρ)

structure Config (U : Set (X d)) (B : Set (X n)) (r : ℕ) (ρ α : ℝ) : Prop where
  op : IsOpen U
  bd : IsBounded U
  ne : U.Nonempty
  base_op : IsOpen B
  base_bd : IsBounded B
  base_ne : B.Nonempty
  free : 1 ≤ r
  density : ρ ∈ Icc (1/2 : ℝ) 2
  error : α ∈ Icc (0 : ℝ) 1
  seq : productDensity U B r ρ α

def polyaAt (B : Set (X n)) (E : ℝ) : Prop := N B E ≤ L n * vol B * E ^ ((n : ℝ)/2)

def phi (d n : ℕ) (x : ℝ) : ℝ := if n = 0 then x else x / slow d x

def relativeLoss (U : Set (X d)) (k ρ : ℝ) : ℝ :=
  max (1 - ρ) 0 + min 1 ρ * (loss (dilate k U) / vol (dilate k U))

def penalty (d : ℕ) (α : ℝ) := α ^ (1 / (2 * (d : ℝ)))

/-- The three estimates of Theorem 9.1 with uniform constants.
The condition on the base ends at nine quarters of the input energy. -/
def AlmostPacking (d : ℕ) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
  ∀ {n r : ℕ} {U : Set (X d)} {B : Set (X n)} {ρ α : ℝ}, Config U B r ρ α →
  ∀ k : ℝ, 0 < k → (r = 1 → ∀ E : ℝ, 0 < E → E ≤ 9*k^2/4 → polyaAt B E) →
    ratio U k ρ ≤ 1 - c * phi d n (gain d (torsionArg U k)) + C * penalty d α ∧
    (∀ e : X d, ‖e‖ = 1 → ratio U k ρ ≤
      1 - c * phi d n (chordGain d (chordArg U k e)) + C * penalty d α) ∧
    ratio U k ρ ≤ 1 - c * heatGain d (relativeLoss U k ρ) + C * penalty d α

/-- Corollary 7.3 for a finite family in a common container, with trivial translation group. -/
def Container (d : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ {m : ℕ} (P : Fin m → Set (X d)) (S : Set (X d)),
    (∀ i, IsOpen (P i)) → (∀ i, IsBounded (P i)) → 0 < totVol P →
    IsOpen S → IsBounded S → (∀ i, P i ⊆ S) →
    ∀ k ζ t : ℝ, 0 < k → 0 < ζ → ζ < 1 / 2 → 0 < t → t < 1 / 32 →
    let q := (1 + ζ) * k
    (∑ i, N (P i) (k^2)) ≤
      N S ((1-t) * q^2) + deficit S ((1-t) * q^2) / (t * q^2) +
      C * t * psi d t * q^(d+2) * (∑ i, torsion (P i)) +
      C * ζ⁻¹ * overlap P ⊥ ^ (1 / (d : ℝ)) * totVol P * k^d

end Packing
