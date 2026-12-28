-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

/-!
# Dirichlet eigenvalue counts for packings and overlapping copies

Theorem numbers as in version 1 of the paper. The hypotheses in Sections 3, 7,
8 and 9 give the precise real phase comparison, Gaussian inequalities and
section estimates used in the proof. All counts include equality.
-/
@[expose] public noncomputable section
open MeasureTheory Set Bornology Filter Topology
open scoped ContDiff Function Gradient ENNReal Asymptotics


namespace DrumPacking.Dirichlet
abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)
variable {d : ℕ}

/-- Squared L² mass, integrated in ambient Lebesgue measure. -/
def mass (u : Space d → ℝ) : ℝ := ∫ x, (u x) ^ 2

/-- Sum of the squares of the Euclidean partial derivatives, integrated on the whole space. -/
def energy (u : Space d → ℝ) : ℝ :=
  ∫ x, ∑ i : Fin d, (fderiv ℝ u x (EuclideanSpace.single i 1)) ^ 2

/-- Real smooth functions with compact support contained in the open set. -/
def testFunctions (U : Set (Space d)) : Submodule ℝ (Space d → ℝ) where
  carrier := {u | ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧ tsupport u ⊆ U}
  zero_mem' := ⟨contDiff_const, HasCompactSupport.zero, by simp⟩
  add_mem' := fun ⟨ha, hb, hc⟩ ⟨hd, he, hf⟩ =>
    ⟨ha.add hd, hb.add he, (tsupport_add _ _).trans (union_subset hc hf)⟩
  smul_mem' := fun c _ ⟨ha,hb,hc⟩ => ⟨contDiff_const.smul ha, hb.smul_left,
    (tsupport_smul_subset_right (fun _ => c) _).trans hc⟩

def dirichletUpperBounds (U : Set (Space d)) (k : ℕ) : Set ℝ :=
  {m : ℝ | ∃ V : Submodule ℝ (Space d → ℝ),
    V ≤ testFunctions U ∧ Module.finrank ℝ V = k + 1 ∧ ∀ u ∈ V, energy u ≤ m * mass u}

/-- The (k + 1)-st variational eigenvalue. Only used for nonempty open U. -/
def eigenvalue (U : Set (Space d)) (k : ℕ) := sInf (dirichletUpperBounds U k)

open Classical in
def count (U : Set (Space d)) (E : ℝ) : ℕ :=
  if U = ∅ then 0 else Set.ncard {k | eigenvalue U k ≤ E}

def cost (U : Set (Space d)) (s : ℝ) (v : Space d → ℝ) :=
  (∫ x in U, (1 - v x) ^ 2) + s * energy v

def loss (U : Set (Space d)) (s : ℝ) : ℝ :=
  sInf (cost U s '' (testFunctions U : Set (Space d → ℝ)))

open Classical in
def rieszMean (γ : ℝ) (U : Set (Space d)) (E : ℝ) : ℝ :=
  if U = ∅ then 0 else ∑' k, max (E - eigenvalue U k) 0 ^ γ

end DrumPacking.Dirichlet

namespace DrumPacking
abbrev X (d : ℕ) := DrumPacking.Dirichlet.Space d
variable {d m n : ℕ}

def vol (U : Set (X d)) : ℝ := (volume U).toReal

/-- Closed Dirichlet count, including ties and multiplicities. The energy is supplied directly. -/
def N (U : Set (X d)) (E : ℝ) : ℝ := (DrumPacking.Dirichlet.count U E : ℝ)

def loss (U : Set (X d)) : ℝ := DrumPacking.Dirichlet.loss U 1

/-- Norm squared of the integral functional for the energy norm on compact smooth tests.
The zero test supplies the value zero, including when the domain is empty. -/
def torsion (U : Set (X d)) : ℝ :=
  sSup ((fun u : X d → ℝ => (∫ x, u x) ^ 2 / DrumPacking.Dirichlet.energy u) ''
    (DrumPacking.Dirichlet.testFunctions U : Set (X d → ℝ)))

def Weyl (γ : ℝ) (d : ℕ) : ℝ :=
  Real.Gamma (1 + γ) / ((4 * Real.pi) ^ ((d : ℝ) / 2) * Real.Gamma (1 + γ + (d : ℝ) / 2))

def L (d : ℕ) : ℝ := Weyl 0 d

def deficit (U : Set (X d)) (a : ℝ) : ℝ :=
  Weyl 1 d * vol U * a ^ (1 + (d : ℝ) / 2) - DrumPacking.Dirichlet.rieszMean 1 U a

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

end DrumPacking

namespace DrumPacking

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

end DrumPacking

namespace DrumPacking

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

end DrumPacking

namespace DrumPacking

/-- Theorem 2.1, nested and packing estimates with the same dimensional conventions. -/
def First (d : ℕ) : Prop :=
  (∃ C : ℝ, 0 < C ∧ Shell.TorsionBound d C) ∧ TorsionPacking d

/-- Theorem 4.1, including the choice of direction separately on each piece. -/
def Fourth (d : ℕ) : Prop :=
  (∃ C : ℝ, 0 < C ∧ Shell.ChordBound d C) ∧ ChordPacking d

end DrumPacking

namespace DrumPacking.Stability
open Classical
variable {d : ℕ}

/-- The values of the potential off the domain play no role. -/
def Potential (F : Set (X d)) (U : X d → ℝ) (M : ℝ) : Prop :=
  AEStronglyMeasurable U (volume.restrict F) ∧ ∀ᵐ x ∂volume.restrict F, U x ∈ Icc 0 M

def upperBounds (F : Set (X d)) (U : X d → ℝ) (k : ℕ) : Set ℝ :=
  {m | ∃ W : Submodule ℝ (X d → ℝ),
    W ≤ DrumPacking.Dirichlet.testFunctions F ∧ Module.finrank ℝ W = k + 1 ∧
    ∀ u ∈ W, DrumPacking.Dirichlet.energy u - (∫ x in F, U x * u x ^ 2) ≤ m * DrumPacking.Dirichlet.mass u}

/-- Min-max on the same real smooth compact core as DrumPacking.Dirichlet. -/
def potentialEigenvalue (F : Set (X d)) (U : X d → ℝ) (k : ℕ) : ℝ :=
  sInf (upperBounds F U k)

/-- Closed count of the Dirichlet Laplacian minus the potential. -/
def potentialCount (F : Set (X d)) (E : ℝ) (U : X d → ℝ) : ℝ :=
  if F = ∅ then 0 else ({k | potentialEigenvalue F U k ≤ E}.ncard : ℝ)

structure Enclosed (F S : Set (X d)) : Prop where
  inner : IsOpen F
  outer : IsOpen S
  bounded : Bornology.IsBounded S
  sub : F ⊆ S
  positive : 0 < vol S

def IsCube (S : Set (X d)) : Prop :=
  ∃ R : ℝ, 0 < R ∧ ∃ φ : X d ≃ᵢ X d, S = φ '' cube d R

def z (F S : Set (X d)) : ℝ := (vol (S \ F) + loss F) / vol S

def CubeEstimate (d : ℕ) (c C M : ℝ) : Prop :=
  ∀ {F S : Set (X d)}, Enclosed F S → IsCube S →
    ∀ {U : X d → ℝ}, Potential F U M →
      potentialCount F 1 U ≤ L d * vol S - c * vol S * heatGain d (z F S) + C * ∫ x in F, U x

def Estimate (d : ℕ) (c C M : ℝ) : Prop :=
  ∀ {F S : Set (X d)}, Enclosed F S → ∀ {U : X d → ℝ}, Potential F U M →
    potentialCount F 1 U ≤ L d * vol S - c * vol S * heatGain d (z F S) +
      C * (loss S + ∫ x in F, U x)

/-- Theorem 3.1, equation (3.1), including omission of the exterior cost for cubes. -/
def Quantitative (d : ℕ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ M : ℝ, 0 < M → ∃ C : ℝ, 0 < C ∧
    Estimate d c C M ∧ CubeEstimate d c C M

def Criterion (d : ℕ) : Prop :=
  ∀ F S : ℕ → Set (X d), (∀ n, Enclosed (F n) (S n)) →
    (fun n => loss (S n)) =o[atTop] (fun n => vol (S n)) →
    ((fun n => N (F n) 1) ~[atTop] (fun n => L d * vol (S n)) ↔
      (fun n => vol (S n \ F n) + loss (F n)) =o[atTop] (fun n => vol (S n)))

/-- The full conclusion of the packing paper, version 1, Theorem 3.1. -/
def Bound (d : ℕ) : Prop := Quantitative d ∧ Criterion d

end DrumPacking.Stability

namespace DrumPacking.PhaseCosts
open Matrix

def interval (h : ℝ) (j : ℕ) := Set.Ioo ((j:ℝ)*h) (((j:ℝ)+1)*h)

namespace Realify
variable {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev RMat (ι : Type) := Matrix ι ι ℝ

structure RPaths (ι E : Type) [AddCommGroup E] [Module ℝ E] (R : ℝ) where
  z : E →ₗ[ℝ] (ℝ → ι → ℝ)
  dz : E →ₗ[ℝ] (ℝ → ι → ℝ)
  deriv : ∀ v t i, HasDerivAt (fun s => z v s i) (dz v t i) t
  cont : ∀ v i, Continuous (fun s => dz v s i)
  left : ∀ v, z v 0 = 0
  right : ∀ v, z v R = 0

variable {E : Type} [AddCommGroup E] [Module ℝ E] {R : ℝ}

def rForm (Z : RPaths ι E R) (h : ℝ) (n : ℕ) (A : ℕ → RMat ι) (v : E) :=
  ∑ j ∈ Finset.range n, ∫ t in interval h j,
    ((∑ i, (Z.dz v t i)^2) - star (Z.z v t) ⬝ᵥ A j *ᵥ Z.z v t)

/-- Finite, equal-interval, full-junction case of the real transfer estimate
from the proof of Theorem 2.1 and Proposition 2.3 of the high-frequency paper,
version 2. The normalized excess is positive semidefinite. The logarithmic upper bound
on the junction cost uses the displayed estimate after (2.1). The given
matrices Q normalize B to the identity and list the generalized eigenvalues. -/
def RealTransfer : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (E : Type) [AddCommGroup E] [Module ℝ E]
    [Module.Finite ℝ E] (R h : ℝ) (n : ℕ), 0 < h → 0 < n → (n:ℝ)*h = R →
  ∀ (Z : RPaths ι E R) (B U : ℕ → RMat ι),
    (∀ j < n, (B j).PosDef) → (∀ j < n, (U j).PosSemidef) →
    (∀ v, v ≠ 0 → rForm Z h n (fun j => B j * B j + (4:ℝ) • U j) v < 0) →
  ∀ α : ℕ → ι → ℝ, (∀ j < n-1, (∀ i, 0 < α j i) ∧ ∃ Q : RMat ι,
    Qᴴ * B j * Q = 1 ∧ Qᴴ * B (j+1) * Q = diagonal (α j)) →
    Real.pi * Module.finrank ℝ E ≤ (∑ j ∈ Finset.range n,
      h * ((B j).trace + 4 * ((B j)⁻¹ * U j).trace)) +
      ∑ j ∈ Finset.range (n-1), (∑ i, |Real.log (α j i)|) / 2

end Realify
end DrumPacking.PhaseCosts

namespace DrumPacking.Product

variable {n r m : ℕ}

def energyY (n r : ℕ) (u : X (n + r) → ℝ) : ℝ :=
  ∫ x, ∑ j : Fin r, (fderiv ℝ u x (EuclideanSpace.single (Fin.natAdd n j) 1)) ^ 2

/-- Section 5. The zero test contributes zero, as in DrumPacking.torsion. -/
def torsionY (n r : ℕ) (F : Set (X (n + r))) : ℝ :=
  sSup ((fun u : X (n + r) → ℝ => (∫ x, u x) ^ 2 / energyY n r u) ''
    (DrumPacking.Dirichlet.testFunctions F : Set (X (n + r) → ℝ)))

def vertical (n r : ℕ) (e : Fin m → X (n + r)) : Prop :=
  ∀ i j, e i (Fin.castAdd r j) = 0

/-- Theorem 5.1. One positive constant works for both estimates and all splits of d. -/
def Bound : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∃ c : ℝ, 0 < c ∧
  ∀ (n r : ℕ), n + r = d → 1 ≤ n → 2 ≤ r →
  ∀ (B : Set (X n)), IsOpen B → Bornology.IsBounded B → B.Nonempty →
  ∀ (R : ℝ), 0 < R → ∀ (F : Set (X (n + r))), IsOpen F → F.Nonempty →
  F ⊆ productBox B r R → ∀ (k : ℝ), 0 < k →
  let V := vol (productBox B r R)
  let ratio := N F (k ^ 2) / (L d * k ^ d * V)
  ratio ≤ 1 - c * gain r (k ^ 2 * torsionY n r F / V) ∧
  ∀ (m : ℕ) (P : Fin m → Set (X (n + r))) (e : Fin m → X (n + r)),
    pieces F P e → vertical n r e →
    ratio ≤ 1 - c * chordGain r (k * chords P e / V)

end DrumPacking.Product

namespace DrumPacking.Filler

/-- Theorem 6.1, with constants uniform over all choices of pieces and directions. -/
def Bound (d : ℕ) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ {m : ℕ} (F S : Set (X d)) (P : Fin m → Set (X d)) (e : Fin m → X d),
      IsOpen F → Bornology.IsBounded F → IsOpen S → Bornology.IsBounded S →
      F ⊆ S → 0 < vol S → pieces F P e →
      ∀ t : ℝ, 0 < t → t < 1 / 32 →
      N F 1 ≤ L d * vol S * (1 - c * t) + C * slow d t * loss S +
        C * t * min (psi d t * torsion F) (chordRate d t * chords P e)

end DrumPacking.Filler

namespace DrumPacking.Gaussian
open Real
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
/-- The Euclidean heat kernel at positive times, as in TauCeti. -/
def heatKernel (t : ℝ) (x : E) : ℝ :=
  (4 * π * t) ^ (-(Module.finrank ℝ E : ℝ) / 2) * exp (-‖x‖ ^ 2 / (4 * t))
end DrumPacking.Gaussian

namespace DrumPacking.Extraction
open DrumPacking.Dirichlet DrumPacking.Gaussian

/-- Gaussian Faber–Krahn in its standard normalization, CCLP (2.6).
Only compact smooth tests are requested, with density (2π)^(-d/2) exp(-|x|²/2). -/
def StandardFK (d : ℕ) (g : ℝ → ℝ) : Prop :=
  ∀ A : Set (X d), IsOpen A →
    (∫ x in A, heatKernel (1/2) x) ∈ Ioo (0 : ℝ) 1 →
    ∀ f : testFunctions A,
      g (∫ x in A, heatKernel (1/2) x) * (∫ x in A, heatKernel (1/2) x * (f.val x)^2) ≤
      ∫ x in A, heatKernel (1/2) x * ‖∇ f.val x‖^2

/-- Distribution function of the standard one-dimensional Gaussian. -/
def gaussianCDF (x : ℝ) := ∫ z in Iio x, heatKernel (1/2) z

/-- Half-space profile facts from CCLP Prop. 2.4 and its proof on pp. 8–9.
The threshold, as opposed to the probability, is the convexity variable. -/
structure Profile (g : ℝ → ℝ) : Prop where
  nonneg : ∀ x ∈ Ioo (0 : ℝ) 1, 0 ≤ g x
  anti : AntitoneOn g (Ioo 0 1)
  localLip : ∀ a b : ℝ, 0 < a → b < 1 → a ≤ b →
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |g x - g y| ≤ L * |x - y|
  halfspaces : (∀ x, gaussianCDF x ∈ Ioo (0 : ℝ) 1) ∧
    StrictAnti (g ∘ gaussianCDF) ∧ ConvexOn ℝ univ (g ∘ gaussianCDF)

/-- Beck–Jerison, arXiv:2102.00571v1, Thm. 3.3 (Beckner–Kenig–Pipher). -/
def Complementary (g : ℝ → ℝ) : Prop :=
  ∀ m ∈ Ioo (0 : ℝ) 1, 2 ≤ g m + g (1-m)

end DrumPacking.Extraction

namespace DrumPacking.Boxes
variable {m : ℕ} {U : Set (X (m+1))} {v b k : ℝ}

/-- The first factor is the chosen vertical axis. The others give all the box axes. -/
abbrev Frame (m : ℕ) := WithLp 2 (ℝ × X m) ≃ₗᵢ[ℝ] X (m+1)

def coord (A : Frame m) : (ℝ × X m) ≃L[ℝ] X (m+1) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (X m)).symm.trans A.toContinuousLinearEquiv

def slice (A : Frame m) (U : Set (X (m+1))) (x : ℝ) : Set (X m) :=
  {y | coord A (x,y) ∈ U}

def heights (A : Frame m) (U : Set (X (m+1))) : Set ℝ :=
  {x | (slice A U x).Nonempty}

def axial (A : Frame m) (U : Set (X (m+1))) := volume.real (heights A U)

/-- Sorted side lengths, with actual minimum b. -/
structure Sides (m : ℕ) (b : ℝ) where
  side : Fin m → ℝ
  pos : 0 < b
  sorted : Monotone side
  least : IsLeast (range side) b

variable {A : Frame m} {D : Sides m b} {S : Set (X m)}

def Sides.size (D : Sides m b) := ∏ i, D.side i

/-- A translate, with no regularity assumption on the choice of its origin. -/
def Fits (D : Sides m b) (S : Set (X m)) : Prop :=
  ∃ t : Fin m → ℝ, ∀ y ∈ S, ∀ i, y i ∈ Icc (t i) (t i + D.side i)

/-- Convexity includes the empty section. -/
structure Layout (U : Set (X (m+1))) (v : ℝ) (A : Frame m) (D : Sides m b) : Prop where
  op : IsOpen U
  bd : IsBounded U
  ne : U.Nonempty
  sections : ∀ᵐ x, Convex ℝ (slice A U x) ∧ Fits D (slice A U x)
  fills : v * axial A U * D.size ≤ vol U

def Stack (U : Set (X (m+1))) (v b : ℝ) : Prop :=
  ∃ (A : Frame m) (D : Sides m b), Layout U v A D

/-- Proposition 8.1. Constants precede the domain, the frame and every side length. -/
def Bound : Prop :=
  ∀ (m : ℕ), 2 ≤ m → ∀ v : ℝ, 0 < v → ∃ c K : ℝ, 0 < c ∧ 0 < K ∧
    ∀ (U : Set (X (m+1))) (b k : ℝ), Stack U v b → 0 < k → K ≤ k*b →
      c * vol U * k^(m+1) / (k*b) ≤ L (m+1) * vol U * k^(m+1) - N U (k^2)

open Metric
open scoped RealInnerProductSpace symmDiff

section
open DrumPacking.Dirichlet

def Trials (U : Set (X (m+1))) (V : Submodule ℝ (X (m+1) → ℝ)) :=
  FiniteDimensional ℝ V ∧ V ≤ testFunctions U ∧
    ∀ u ∈ V, u ≠ 0 → energy u < mass u

def Admissible (A : Frame m) (V : Submodule ℝ (X (m+1) → ℝ)) (a b : ℝ)
    (S : Set (X m)) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∀ u ∈ V, ∀ x ∈ Icc a b, ∀ y, coord A (x,y) ∈ tsupport u →
    ball y r ⊆ S

def TrialPhase (w ε : ℝ) (speed : Set (X m) → Finset (X m) → ℝ) : Prop :=
  ∀ (U : Set (X (m+1))), IsOpen U → IsBounded U → U.Nonempty →
    ∀ (A : Frame m) V, Trials U V →
    ∀ (a : ℕ → ℝ) (n N : ℕ) (d : ℝ), 0 < d →
    (∀ i, a i + N*d = a (i+1)) → heights A U ⊆ Ioo (a 0) (a n) →
    ∀ P : ℕ → Finset (X m),
    (∀ i, (P i : Set (X m)).Pairwise fun z y => 3*w ≤ dist z y) →
    ∀ y : ℕ → ℕ → ℝ,
    (∀ i j, j < N → Convex ℝ (slice A U (y i j)) ∧
      Admissible A V (a i + j*d) (a i + ↑(j+1:ℕ)*d)
      (slice A U (y i j))) →
    Real.pi * Module.finrank ℝ V ≤ ∑ i ∈ Finset.range n,
      ((∑ j ∈ Finset.range N, d * speed (slice A U (y i j)) (P i)) + 2*ε*(P i).card)

end

def tube (S : Set (X m)) (R : ℝ) :=
  {x : X m | ∃ y ∈ frontier S, dist x y < R}

/-- Local plane condition (A2.5) with a signed distance given by a unit normal. -/
def FlatAt (S : Set (X m)) (R ρ : ℝ) (x : X m) : Prop :=
  ∃ (n : X m) (c : ℝ), ‖n‖ = 1 ∧ ∀ z ∈ Metric.ball x (2*R),
    (ρ/2 < ⟪z,n⟫ - c → z ∈ S) ∧ (⟪z,n⟫ - c < -ρ/2 → z ∉ closure S)

def Spaced (w : ℝ) (P : Finset (X m)) :=
  (P : Set (X m)).Pairwise fun z y => 3*w ≤ dist z y

def Good (S : Set (X m)) (w : ℝ) (z : X m) :=
  Metric.ball z 1 ⊆ S ∧ ∃ y ∈ frontier S, dist z y ≤ w

def Usable (S : Set (X m)) := IsOpen S ∧ IsBounded S ∧ Convex ℝ S

/-- The cost integrates the scalar index over 0 < s ≤ 2. -/
def cost (f : ℝ → ℝ) := ∫ s in Ioc 0 2, f s

/-- Scalar data for the empty-list index d_T in (A2.1), including the
exterior bound (A2.3) for convex sections. -/
structure Hemisphere (m : ℕ) where
  T : Set (X m) → ℝ → ℝ
  nonneg : ∀ S, Usable S → ∀ s > 0, 0 ≤ T S s
  anti : ∀ S, Usable S → AntitoneOn (T S) (Ioi 0)
  exterior : ∃ C : ℝ, 0 < C ∧ ∀ S, Usable S → ∀ s : ℝ, 0 < s → s ≤ 1/2 →
    T S s ≤ C * vol (tube S 1) * (1 + Real.log (1/s))^(m+3)
  empty : T ∅ = 0

/-- Scalar consequences of §A2 for a fixed collar w+2 and tolerance τ.
The scalar functions B and tr satisfy the bounds below jointly. The phase
bound uses tr plus the integrated cost of B. The empty list gives T.T.
The insertion bounds use the refinement from A8.2. -/
structure Packets (T : Hemisphere m) (p w τ : ℝ) where
  ε : ℝ
  R : ℝ
  ρ : ℝ
  C : ℝ
  eps : 0 < ε ∧ ε < 1/8
  radius : 10 < R
  tolerance : 0 < ρ ∧ ρ < 1
  pos : 0 < C
  B : Set (X m) → Finset (X m) → ℝ → ℝ
  tr : Set (X m) → Finset (X m) → ℝ
  phase : TrialPhase w ε (fun S P => tr S P + cost (B S P))
  empty : ∀ S, B S ∅ = T.T S
  nonneg : ∀ S, Usable S → ∀ P, Spaced w P → ∀ s > 0, 0 ≤ B S P s
  anti : ∀ S, Usable S → ∀ P, Spaced w P → AntitoneOn (B S P) (Ioi 0)
  rank : ∀ S, Usable S → ∀ P, Spaced w P → ∀ s > 0, B S P s ≤ T.T S s + 3*P.card
  localize : ∀ S, Usable S → ∀ P, Spaced w P → (∀ z ∈ P, Good S w z) →
    ∀ Y : Set (X m), MeasurableSet Y → IsBounded Y →
      (∀ x ∈ tube S R, x ∉ Y → FlatAt S R ρ x) → B S P (4*τ*ε) ≤ C * vol Y
  trace : ∀ S, Usable S → ∀ P, Spaced w P → ∀ J : Finset (X m), J ⊆ P →
    (∀ z ∈ J, Good S w z) →
      tr S P ≤ Real.pi * L (m+1) * vol S - ε*p*J.card
  insert_low : ∀ S, Usable S → ∀ P, Spaced w P → ∀ J : Finset (X m), J ⊆ P →
    ∀ s : ℝ, 0 < s → s < 12*ε → B S P s ≤ B S J s + 3*((P.card : ℝ) - J.card)
  insert_high : ∀ S, Usable S → ∀ P, Spaced w P → ∀ J : Finset (X m), J ⊆ P →
    ∀ s : ℝ, 12*ε ≤ s → B S P s ≤ B S J (s/2)

def A2 (T : Hemisphere m) : Prop :=
  ∃ p : ℝ, 0 < p ∧ p ≤ 1 ∧ ∀ w : ℝ, 12 ≤ w → ∀ τ : ℝ, 0 < τ →
    Nonempty (Packets T p w τ)

/-- B1.1 at unit frequency in the given frame. W bounds the transverse
volume differences for shifts of length at most one. The axial shift t
also has absolute value at most one. -/
def B1 (m : ℕ) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (U : Set (X (m+1))), IsOpen U → IsBounded U →
    ∀ (A : Frame m) (W : ℝ),
    (∀ z : X m, ‖z‖ ≤ 1 → vol (U ∆ shift U (coord A (0,z))) ≤ W) →
    ∀ t : ℝ, |t| ≤ 1 →
      c * vol (U ∆ shift U (coord A (t,0))) - C * W ≤ L (m+1)*vol U - N U 1

/-- The local strip condition in the proof of A10.2. Finite endpoints suffice on
each ball. The lower interior may be empty for thin sections. -/
def StripAt (S : Set (X m)) (R ρ : ℝ) (x : X m) : Prop :=
  ∃ (n : X m) (a b : ℝ), ‖n‖ = 1 ∧ a ≤ b ∧ ∀ z ∈ ball x (2*R),
    (a+ρ/2 < ⟪z,n⟫ → ⟪z,n⟫ < b-ρ/2 → z ∈ S) ∧
    (⟪z,n⟫ < a-ρ/2 ∨ b+ρ/2 < ⟪z,n⟫ → z ∉ closure S)

/-- Scalar localization input from the last two paragraphs of the proof of
the high-frequency paper, version 2, A10.2. For s > 0 the strip condition
outside Y bounds the scalar index T.T S s by C times the volume of Y.
There is no enclosing set or projection estimate among the hypotheses. -/
def StripLocalization (T : Hemisphere m) : Prop :=
  ∀ s : ℝ, 0 < s → ∃ R ρ C : ℝ, 10 < R ∧ 0 < ρ ∧ ρ < 1 ∧ 0 < C ∧
    ∀ S, Usable S → ∀ Y : Set (X m), MeasurableSet Y → IsBounded Y →
      (∀ x ∈ tube S R, x ∉ Y → StripAt S R ρ x) → T.T S s ≤ C * vol Y

end DrumPacking.Boxes

namespace DrumPacking

/-- Corollary 9.2. The constants depend only on the dimension and filling ratio. -/
def Stacks : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∀ v : ℝ, 0 < v → ∃ c ε : ℝ, 0 < c ∧ 0 < ε ∧
    ∀ {n r : ℕ} {U : Set (X (m+1))} {B : Set (X n)} {b ρ α : ℝ},
      Boxes.Stack U v b → Config U B r ρ α → 1 - ε ≤ ρ → α ≤ ε →
      (r = 1 → ∀ E : ℝ, 0 < E → polyaAt B E) →
      ∀ k : ℝ, 0 < k →
        c * vol U * k^(m+1) / (1+k*b) ≤ L (m+1) * vol U * k^(m+1) - N U (k^2)

end DrumPacking

namespace DrumPacking.Paper

/-- Theorem 2.1. In dimension at least two, the nested torsion estimate holds for bounded open sets
F inside S and 0 < t < 1/32. The packing estimate uses a bounded nonempty open tile, disjoint
rigid copies in cubes, their upper density and any positive frequency. -/
theorem theorem_2_1 {d : ℕ} (hd : 2 ≤ d) : First d := by sorry

/-- Theorem 3.1. Given RealTransfer, the count estimate holds in dimension at least two for bounded
open sets F inside S with positive enclosing volume. The attractive potential on F is measurable
and lies between zero and a fixed positive bound almost everywhere. The enclosing error drops
out for a cube. The asymptotic criterion concerns zero potential and sequences with negligible
relative enclosing loss. -/
theorem theorem_3_1 {d : ℕ} (hd : 2 ≤ d) (ht : PhaseCosts.Realify.RealTransfer) : Stability.Bound d := by sorry

/-- Theorem 4.1. In dimension at least two, the nested chord estimate for 0 < t < 1/32 uses a
bounded open container and a finite disjoint union of bounded open pieces inside it with a unit
direction on each piece. The packing bound uses a bounded nonempty open tile, disjoint rigid
copies in cubes, their upper density, any positive frequency and any unit direction. -/
theorem theorem_4_1 {d : ℕ} (hd : 2 ≤ d) : Fourth d := by sorry

/-- Theorem 5.1. At each positive frequency the estimates apply to any nonempty open subset of the
product of a bounded nonempty open base of positive dimension and a cube of dimension at least
two and positive finite side length. The chord estimate uses a finite disjoint decomposition
into bounded open pieces with unit directions in the cube factor. -/
theorem theorem_5_1 : Product.Bound := by sorry

/-- Theorem 6.1. In dimension at least two, for 0 < t < 1/32, lower-energy exterior filling gives
the smaller of the torsion and chord costs. The enclosing set is bounded and open with positive
volume. The inner set is a finite disjoint union of bounded open pieces with a unit direction on
each piece. -/
theorem theorem_6_1 {d : ℕ} (hd : 2 ≤ d) : Filler.Bound d := by sorry

/-- Theorem 7.1. In dimension at least two, given the three Gaussian inequalities for a common
profile, take a finite family of bounded open sets of positive total volume and a discrete
translation subgroup. At each positive frequency one choice of open subsets has pairwise
disjoint translates and works for every relative frequency increase strictly between zero and
one half. -/
theorem theorem_7_1 {d : ℕ} (hd : 2 ≤ d) {g : ℝ → ℝ}
    (fk : Extraction.StandardFK d g) (profile : Extraction.Profile g)
    (pair : Extraction.Complementary g) : Extraction.Bound d := by sorry

/-- Corollary 7.3. In dimension at least two, given the three Gaussian inequalities for a common
profile, the container estimate applies to a finite family of bounded open sets of positive
total volume inside a bounded open container. The subgroup is trivial, k > 0, 0 < ζ < 1/2 and 0
< t < 1/32. -/
theorem corollary_7_3 {d : ℕ} (hd : 2 ≤ d) {g : ℝ → ℝ}
    (fk : Extraction.StandardFK d g) (profile : Extraction.Profile g)
    (pair : Extraction.Complementary g) : Container d := by sorry

/-- Proposition 8.1. In dimension m + 1 with m at least two, use A2 and StripLocalization for one
common index per m and the translation bound B1. A bounded nonempty open stack must have almost
every section convex and inside a translate of a fixed box and satisfy the positive filling
condition. Positive frequency times the shortest box side must reach a threshold depending only
on dimension and filling. -/
theorem proposition_8_1
    (phase : ∀ m : ℕ, 2 ≤ m → ∃ T : Boxes.Hemisphere m, Boxes.A2 T ∧ Boxes.StripLocalization T)
    (motion : ∀ m : ℕ, 2 ≤ m → Boxes.B1 m) : Boxes.Bound := by sorry

/-- Theorem 9.1. Given RealTransfer and the three Gaussian inequalities for a common profile, take a
bounded nonempty open tile in dimension at least two and a bounded nonempty open base. At least
one coordinate is free. The common positive side length in the free directions tends to
infinity. Product configurations have limiting copy-volume density counting multiplicity in
[1/2,2] and overlap at most α in [0,1] for collections of positive volume. At frequency k > 0
the base bound through 9k²/4 is required when one coordinate is free. The chord estimate allows
any unit direction. -/
theorem theorem_9_1 {d : ℕ} (hd : 2 ≤ d) (ht : PhaseCosts.Realify.RealTransfer) {g : ℝ → ℝ}
    (fk : Extraction.StandardFK d g) (profile : Extraction.Profile g)
    (pair : Extraction.Complementary g) : AlmostPacking d := by sorry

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
    (motion : ∀ m : ℕ, 2 ≤ m → Boxes.B1 m) : Stacks := by sorry

end DrumPacking.Paper
