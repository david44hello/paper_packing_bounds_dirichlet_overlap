-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Section 3. Finite orthonormal coordinates for the two forms.
module
public import Packing.Core
public import Packing.Stability.Gram

@[expose] public noncomputable section
open Set
namespace Packing.GramFactor
open Classical Stability Stability.Fourier Stability.Diagonal
variable {ι : Type} {n m : ℕ}

/-- Restrict to the span of precisely the selected columns. Neither independence nor
positive definiteness of the Gram matrix is required. -/
theorem finite_coordinates {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : Finset ι) (Y : ι → H) :
    ∃ n : ℕ, ∃ Z : ι → Output n, ∀ x : ι → ℂ,
      ‖push T Z x‖ = ‖∑ i ∈ T, x i • Y i‖ := by
  let S := Submodule.span ℂ (Y '' (T : Set ι))
  let _ : FiniteDimensional ℂ S :=
    FiniteDimensional.span_of_finite ℂ (T.finite_toSet.image Y)
  let e := (stdOrthonormalBasis ℂ S).repr
  let v := fun i : ι => if h : i ∈ T then
    (⟨Y i,Submodule.subset_span (mem_image_of_mem Y h)⟩ : S) else 0
  refine ⟨Module.finrank ℂ S,fun i => e (v i),fun x => ?_⟩
  have he : push T (fun i => e (v i)) x = e (∑ i ∈ T, x i • v i) := by
    simp only [push,LinearMap.sum_apply,LinearMap.smulRight_apply,LinearMap.proj_apply,
      map_sum,map_smul]
  have hs : S.subtype (∑ i ∈ T, x i • v i) = ∑ i ∈ T, x i • Y i := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    simp [v,hi]
  rw [he,e.norm_map,← hs]
  rfl

theorem push_apply (T : Finset ι) (Y : ι → Output n) (x : ι → ℂ) (j : Fin n) :
    push T Y x j = ∑ i ∈ T, x i * Y i j := by
  change (coord n (push T Y x)) j = _
  simp only [push,LinearMap.sum_apply,LinearMap.smulRight_apply,LinearMap.proj_apply,
    map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rfl

/-- Put the two Euclidean spans into separate coordinate blocks. The Boolean sign
is true on the first block, as in the signed Schur comparison. -/
theorem join_coordinates (T : Finset ι) (A : ι → Output n) (B : ι → Output m) :
    ∃ s : Fin (n+m) → Bool, ∃ Z : ι → Output (n+m), ∀ x : ι → ℂ,
      positiveHalf s (push T Z x) = ‖push T A x‖^2 ∧
      negativeHalf s (push T Z x) = ‖push T B x‖^2 := by
  let e : Fin n ⊕ Fin m ≃ Fin (n+m) := finSumFinEquiv
  let s := fun j => Sum.elim (fun _ => true) (fun _ => false) (e.symm j)
  let Z : ι → Output (n+m) := fun i => WithLp.toLp 2 fun j =>
    Sum.elim (A i).ofLp (B i).ofLp (e.symm j)
  refine ⟨s,Z,fun x => ?_⟩
  have ha (i : Fin n) : push T Z x (e (Sum.inl i)) = push T A x i := by
    simp [push_apply,Z]
  have hb (i : Fin m) : push T Z x (e (Sum.inr i)) = push T B x i := by
    simp [push_apply,Z]
  constructor
  · rw [positiveHalf,← e.sum_comp,Fintype.sum_sum_type,EuclideanSpace.norm_sq_eq]
    simp [s,ha]
  · rw [negativeHalf,← e.sum_comp,Fintype.sum_sum_type,EuclideanSpace.norm_sq_eq]
    simp [s,hb]

end Packing.GramFactor
