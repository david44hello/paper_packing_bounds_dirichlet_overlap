-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Packing.PhaseCosts.Transfer

@[expose] public noncomputable section
open MeasureTheory Set
namespace Packing.PhaseCosts
open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
variable {ι : Type} [Fintype ι] [DecidableEq ι]

private theorem inverse_of_frame {A Q : Mat ι} (h : Qᴴ * A * Q = 1) :
    Q * Qᴴ = A⁻¹ := by
  have h' : Q * (Qᴴ * A) = 1 := mul_eq_one_comm.mp h
  exact (Matrix.inv_eq_left_inv (show Q * Qᴴ * A = 1 by rwa [mul_assoc])).symm

private theorem first_frame {B C : Mat ι} (hb : B.PosDef) (hc : C.PosDef) :
    ∃ (Q : Mat ι) (α : ι → ℝ), (∀ i, 0 < α i) ∧ Qᴴ * B * Q = 1 ∧
      Qᴴ * C * Q = diagR α := by
  obtain ⟨Y,hY⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hb.inv.posSemidef.nonneg
  let S := Yᴴ
  have hs : S * Sᴴ = B⁻¹ := by rw [hY]; simp [S,Matrix.star_eq_conjTranspose]
  have hs' : Sᴴ * B * S = 1 := by
    apply mul_eq_one_comm.mpr
    rw [← mul_assoc,hs,Matrix.nonsing_inv_mul B ((isUnit_iff_isUnit_det _).mp hb.isUnit)]
  have hu : IsUnit S := (isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_det_of_left_inverse hs')
  have hd := hc.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit hu)
  let U : Mat ι := hd.isHermitian.eigenvectorUnitary
  have hu' : Uᴴ * U = 1 := hd.isHermitian.eigenvectorUnitary.property.1
  refine ⟨S * U,hd.isHermitian.eigenvalues,hd.eigenvalues_pos,?_,?_⟩
  · rw [conjTranspose_mul, mul_assoc _ _ B, ← mul_assoc, mul_assoc Uᴴ,
        hs',mul_one,hu']
  · have he := hd.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at he
    rw [conjTranspose_mul, mul_assoc _ _ C, ← mul_assoc, mul_assoc Uᴴ]
    exact he

/-- Normalize the eigenvectors for both metrics. Each eigenvalue is paired
with its reciprocal when the roles of the metrics are interchanged. -/
theorem exists_relative {B C : Mat ι} (hb : B.PosDef) (hc : C.PosDef) :
    Nonempty (Relative B C) := by
  obtain ⟨Q,α,hα,hq,ha⟩ := first_frame hb hc
  let D := diagR (fun i => (Real.sqrt (α i))⁻¹)
  have hd : Dᴴ = D := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [D,diagR]
    · simp [D,diagR,hij,Ne.symm hij]
  have he : D * D = diagR (fun i => (α i)⁻¹) := by
    unfold D diagR
    rw [diagonal_mul_diagonal]
    congr 1
    funext i
    rw [← Complex.ofReal_mul,← mul_inv,Real.mul_self_sqrt (hα i).le]
  have hd' : D * diagR α * D = 1 := by
    unfold D diagR
    rw [diagonal_mul_diagonal,diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst j
      rw [diagonal_apply_eq,one_apply_eq,mul_right_comm,← Complex.ofReal_mul,← mul_inv,
        Real.mul_self_sqrt (hα i).le,← Complex.ofReal_mul,inv_mul_cancel₀ (hα i).ne',
        Complex.ofReal_one]
    · simp [hij]
  have hp : (Q * D)ᴴ * C * (Q * D) = 1 := by
    rw [conjTranspose_mul,hd,mul_assoc _ _ C,← mul_assoc,mul_assoc D,ha,hd']
  refine ⟨⟨α,hα,Q,Q*D,inverse_of_frame hq,inverse_of_frame hp,hq,hp,ha,?_⟩⟩
  rw [conjTranspose_mul,hd,mul_assoc _ _ B,← mul_assoc,mul_assoc D,hq,mul_one,he]

end Packing.PhaseCosts
