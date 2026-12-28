-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Packing.PhaseCosts.RealMatrices

@[expose] public noncomputable section
open MeasureTheory Set
namespace Packing.PhaseCosts
open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
variable {ι : Type} [Fintype ι] [DecidableEq ι]

namespace Realify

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

variable [Module ℂ E] [IsScalarTower ℝ ℂ E]

def realMap (L : E →ₗ[ℂ] (ℝ → ι → ℂ)) : E →ₗ[ℝ] (ℝ → ι ⊕ ι → ℝ) where
  toFun v t := parts (L v t)
  map_add' v w := by
    ext t i
    cases i <;> simp [parts]
  map_smul' c v := by
    ext t i
    rw [← IsScalarTower.algebraMap_smul ℂ c v]
    cases i <;> simp [parts]

def paths (Z : Paths ι E R) : RPaths (ι ⊕ ι) E R where
  z := realMap Z.z
  dz := realMap Z.dz
  deriv v t i := by
    cases i with
    | inl i => exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (Z.deriv v t i)
    | inr i => exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (Z.deriv v t i)
  cont v i := by
    cases i with
    | inl i => exact Complex.continuous_re.comp (Z.cont v i)
    | inr i => exact Complex.continuous_im.comp (Z.cont v i)
  left v := by
    ext i
    cases i <;> simp [realMap,parts,Z.left]
  right v := by
    ext i
    cases i <;> simp [realMap,parts,Z.right]

omit [DecidableEq ι] in
theorem forms (Z : Paths ι E R) (h : ℝ) (n : ℕ) (A : ℕ → Mat ι) (v : E) :
    rForm (paths Z) h n (fun j => blocks (A j)) v = stepForm Z h n A v := by
  change (∑ j ∈ Finset.range n, ∫ t in interval h j,
    ((∑ i, (parts (Z.dz v t) i)^2) -
      star (parts (Z.z v t)) ⬝ᵥ blocks (A j) *ᵥ parts (Z.z v t))) = _
  simp only [norm,form,stepForm]

end Realify
end Packing.PhaseCosts
