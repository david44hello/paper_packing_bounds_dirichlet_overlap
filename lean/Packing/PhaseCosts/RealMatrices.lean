-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Packing.PhaseCosts.Transfer

@[expose] public noncomputable section
open MeasureTheory Set
namespace Packing.PhaseCosts
open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
variable {ι : Type} [Fintype ι] [DecidableEq ι]

namespace Realify
abbrev RMat (ι : Type) := Matrix ι ι ℝ

def parts (v : ι → ℂ) : ι ⊕ ι → ℝ :=
  Sum.elim (fun i => (v i).re) (fun i => (v i).im)

def blocks (A : Mat ι) : RMat (ι ⊕ ι) :=
  fromBlocks (A.map Complex.re) (-(A.map Complex.im)) (A.map Complex.im) (A.map Complex.re)

omit [DecidableEq ι] [Fintype ι] in
theorem onto : Function.Surjective (parts (ι := ι)) := by
  intro u
  refine ⟨fun i => ⟨u (.inl i),u (.inr i)⟩,?_⟩
  funext i
  cases i <;> rfl

omit [DecidableEq ι] in
theorem mul_parts (A : Mat ι) (v : ι → ℂ) : blocks A *ᵥ parts v = parts (A *ᵥ v) := by
  funext i
  cases i <;>
    simp [blocks,parts,Matrix.mulVec,dotProduct,Fintype.sum_sum_type,Complex.re_sum,
      Complex.im_sum,Complex.mul_re,Complex.mul_im,Finset.sum_add_distrib,
      sub_eq_add_neg,add_comm]

omit [DecidableEq ι] in
theorem mul (A B : Mat ι) : blocks (A * B) = blocks A * blocks B := by
  apply Matrix.mulVec_injective
  funext u
  obtain ⟨v,rfl⟩ := onto u
  rw [← mulVec_mulVec, mul_parts,mul_parts,mul_parts,mulVec_mulVec]

theorem one : blocks (1 : Mat ι) = 1 := by
  apply Matrix.mulVec_injective
  funext u
  obtain ⟨v,rfl⟩ := onto u
  rw [mul_parts,one_mulVec,one_mulVec]

theorem inv {A : Mat ι} (ha : A.PosDef) : blocks A⁻¹ = (blocks A)⁻¹ := by
  symm
  apply Matrix.inv_eq_left_inv
  rw [← mul,Matrix.nonsing_inv_mul A ((isUnit_iff_isUnit_det _).mp ha.isUnit),one]

omit [DecidableEq ι] [Fintype ι] in
theorem adjoint (A : Mat ι) : blocks Aᴴ = (blocks A)ᴴ := by
  ext i j
  cases i <;> cases j <;> simp [blocks]

omit [DecidableEq ι] [Fintype ι] in
theorem add_smul (A B : Mat ι) (x : ℝ) : blocks (A + x • B) = blocks A + x • blocks B := by
  ext i j
  cases i <;> cases j <;> simp [blocks,Complex.real_smul]
  ring

omit [Fintype ι] in
theorem diag (α : ι → ℝ) : blocks (diagR α) = diagonal (Sum.elim α α) := by
  ext i j
  cases i <;> cases j <;> simp [diagR,blocks,Matrix.diagonal_apply,apply_ite] <;> split <;> simp_all

omit [DecidableEq ι] in
theorem trace (A : Mat ι) : (blocks A).trace = 2 * tr A := by
  simp [Matrix.trace,tr_eq,blocks,Fintype.sum_sum_type,two_mul]

omit [DecidableEq ι] in
theorem form (A : Mat ι) (v : ι → ℂ) :
    star (parts v) ⬝ᵥ blocks A *ᵥ parts v = quad A v := by
  rw [mul_parts]
  simp [quad,dotProduct,parts,Fintype.sum_sum_type,Complex.re_sum,
    Complex.mul_re,Finset.sum_add_distrib]

omit [DecidableEq ι] in
theorem norm (v : ι → ℂ) : (∑ i, (parts v i)^2) = ∑ i, ‖v i‖^2 := by
  simp_rw [Complex.sq_norm]
  simp [parts,Fintype.sum_sum_type,Complex.normSq_apply,
    sq,Finset.sum_add_distrib]

omit [DecidableEq ι] in
theorem positive {A : Mat ι} (ha : A.PosDef) : (blocks A).PosDef := by
  apply Matrix.posDef_iff_dotProduct_mulVec.mpr
  refine ⟨show (blocks A)ᴴ = blocks A by rw [← adjoint,ha.isHermitian.eq],?_⟩
  intro u hu
  obtain ⟨v,rfl⟩ := onto u
  have hv : v ≠ 0 := by
    rintro rfl
    apply hu
    funext i
    cases i <;> simp [parts]
  rw [form]
  exact (Complex.pos_iff.mp (ha.dotProduct_mulVec_pos hv)).1

omit [DecidableEq ι] in
theorem nonnegative {A : Mat ι} (ha : A.PosSemidef) : (blocks A).PosSemidef := by
  apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
  refine ⟨show (blocks A)ᴴ = blocks A by rw [← adjoint,ha.isHermitian.eq],?_⟩
  intro u
  obtain ⟨v,rfl⟩ := onto u
  rw [form]
  exact (Complex.nonneg_iff.mp (ha.dotProduct_mulVec_nonneg v)).1

end Realify
end Packing.PhaseCosts
