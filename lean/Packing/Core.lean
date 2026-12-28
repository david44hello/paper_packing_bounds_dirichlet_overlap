-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Common variational objects and geometric conventions for the packing estimates.
module
public import Mathlib
public import HeatDomain

@[expose] public noncomputable section
open MeasureTheory Set
open scoped ContDiff Function
namespace Packing
abbrev X (d : ℕ) := HeatDomain.Space d
variable {d m n : ℕ}

def vol (U : Set (X d)) : ℝ := (volume U).toReal

/-- Closed Dirichlet count, including ties and multiplicities. The energy is supplied directly. -/
def N (U : Set (X d)) (E : ℝ) : ℝ := (HeatDomain.count U E : ℝ)

def loss (U : Set (X d)) : ℝ := HeatDomain.loss U 1

/-- Norm squared of the integral functional for the energy norm on compact smooth tests.
The zero test supplies the value zero, including when the domain is empty. -/
def torsion (U : Set (X d)) : ℝ :=
  sSup ((fun u : X d → ℝ => (∫ x, u x) ^ 2 / HeatDomain.energy u) ''
    (HeatDomain.testFunctions U : Set (X d → ℝ)))

def Weyl (γ : ℝ) (d : ℕ) : ℝ :=
  Real.Gamma (1 + γ) / ((4 * Real.pi) ^ ((d : ℝ) / 2) * Real.Gamma (1 + γ + (d : ℝ) / 2))

def L (d : ℕ) : ℝ := Weyl 0 d

def deficit (U : Set (X d)) (a : ℝ) : ℝ :=
  Weyl 1 d * vol U * a ^ (1 + (d : ℝ) / 2) - HeatDomain.rieszMean 1 U a

def psi (d : ℕ) (t : ℝ) : ℝ :=
  if d = 2 then Real.sqrt t else t * Real.log (Real.exp 1 / t)

def chordRate (d : ℕ) (t : ℝ) : ℝ :=
  if d = 2 then Real.sqrt t else t * Real.log (Real.exp 1 / t) ^ 2

def gain (d : ℕ) (M : ℝ) : ℝ :=
  if d = 2 then ((1 + M)^2)⁻¹ else ((1 + M) * Real.log (Real.exp 1 + M))⁻¹

def chordGain (d : ℕ) (M : ℝ) : ℝ :=
  if d = 2 then ((1 + M)^2)⁻¹ else ((1 + M) * Real.log (Real.exp 1 + M)^2)⁻¹

def heatGain (d : ℕ) (z : ℝ) : ℝ :=
  if d = 2 then z ^ 2 else z / Real.log (Real.exp 1 / z) ^ 4

def slow (d : ℕ) (t : ℝ) : ℝ :=
  let l := Real.log (Real.log (100 / t))
  (1 + l / Real.log (2 + l)) ^ (1 - 1 / (d : ℝ))

/-- Length of the connected component of the line section through the given point. -/
def chordLength (U : Set (X d)) (e x : X d) : ℝ :=
  (volume (connectedComponentIn {s : ℝ | x + s • e ∈ U} 0)).toReal

def chord (U : Set (X d)) (e : X d) : ℝ := ∫ x in U, chordLength U e x

def pieces (F : Set (X d)) (P : Fin m → Set (X d)) (e : Fin m → X d) : Prop :=
  (∀ i, IsOpen (P i) ∧ Bornology.IsBounded (P i) ∧ ‖e i‖ = 1) ∧
  Pairwise (Disjoint on P) ∧ F = ⋃ i, P i

def chords (P : Fin m → Set (X d)) (e : Fin m → X d) : ℝ :=
  ∑ i, chord (P i) (e i)

def cube (d : ℕ) (R : ℝ) : Set (X d) := {x | ∀ i, x i ∈ Ioo 0 R}

def productBox (B : Set (X n)) (r : ℕ) (R : ℝ) : Set (X (n+r)) :=
  {x | (WithLp.toLp 2 fun i : Fin n => x (Fin.castAdd r i)) ∈ B ∧
    ∀ j : Fin r, x (Fin.natAdd n j) ∈ Ioo 0 R}

def shift (U : Set (X d)) (h : X d) : Set (X d) := {x | x - h ∈ U}
def dilate (k : ℝ) (U : Set (X d)) : Set (X d) := (fun x => k • x) '' U

def totVol (P : Fin m → Set (X d)) : ℝ := ∑ i, vol (P i)

def affected (P : Fin m → Set (X d)) (Λ : AddSubgroup (X d)) (i : Fin m) : Set (X d) :=
  {x | x ∈ P i ∧ ∃ j, ∃ h ∈ Λ, (j ≠ i ∨ h ≠ 0) ∧ x ∈ shift (P j) h}

def overlap (P : Fin m → Set (X d)) (Λ : AddSubgroup (X d)) : ℝ :=
  (∑ i, vol (affected P Λ i)) / totVol P

end Packing
