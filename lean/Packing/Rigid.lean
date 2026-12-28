-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Packing.Fields

@[expose] public noncomputable section
open MeasureTheory Bornology Filter Set Topology
open scoped Function
namespace Packing

open scoped ContDiff RealInnerProductSpace
namespace Motion
variable {d : ℕ} {U : Set (X d)} {u : X d → ℝ}

def push (f : X d ≃ᵢ X d) : (X d → ℝ) ≃ₗ[ℝ] (X d → ℝ) where
  toFun u := u ∘ f.symm
  invFun v := v ∘ f
  left_inv u := by ext; simp
  right_inv v := by ext; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma as_affine (f : X d ≃ᵢ X d) :
    (f : X d → X d) = fun x => f.toRealLinearIsometryEquiv x + f 0 := by
  ext x : 1
  simp

lemma preserved (f : X d ≃ᵢ X d) (hu : u ∈ HeatDomain.testFunctions U) :
    push f u ∈ HeatDomain.testFunctions (f '' U) := by
  have hc : IsCompact (f '' tsupport u) := hu.2.1.image f.continuous
  have hs : tsupport (push f u) ⊆ f '' tsupport u := by
    apply closure_minimal _ hc.isClosed
    intro x hx
    exact ⟨f.symm x, subset_closure (show f.symm x ∈ Function.support u from hx),
      f.apply_symm_apply x⟩
  refine ⟨hu.1.comp ?_,hc.of_isClosed_subset isClosed_closure hs,hs.trans (image_mono hu.2.2)⟩
  rw [as_affine]
  exact f.symm.toRealLinearIsometryEquiv.toContinuousLinearEquiv.contDiff.add contDiff_const

private lemma grad_sq (A : X d →L[ℝ] ℝ) :
    (∑ i : Fin d, (A (EuclideanSpace.single i 1))^2) = ‖A‖^2 := by
  let g := (InnerProductSpace.toDual ℝ (X d)).symm A
  have hg (w : X d) : ⟪g,w⟫ = A w := InnerProductSpace.toDual_symm_apply
  have hn : ‖g‖ = ‖A‖ := (InnerProductSpace.toDual ℝ (X d)).symm.norm_map A
  rw [← hn,EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [← hg,EuclideanSpace.inner_single_right,Real.norm_eq_abs]

private lemma op_norm (A : X d →L[ℝ] ℝ) (g : X d ≃ₗᵢ[ℝ] X d) :
    ‖A.comp g.toContinuousLinearEquiv.toContinuousLinearMap‖ = ‖A‖ := by
  let B := A.comp g.toContinuousLinearEquiv.toContinuousLinearMap
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro x
    exact (A.le_opNorm (g x)).trans_eq (by rw [g.norm_map])
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro x
    obtain ⟨y,rfl⟩ := g.surjective x
    rw [g.norm_map]
    exact B.le_opNorm y

lemma energy (f : X d ≃ᵢ X d) (hu : ContDiff ℝ ∞ u) :
    HeatDomain.energy (push f u) = HeatDomain.energy u := by
  let A := f.symm.toRealLinearIsometryEquiv
  have hdf (x : X d) : HasFDerivAt f.symm A.toContinuousLinearEquiv.toContinuousLinearMap x := by
    rw [as_affine]
    exact A.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.add_const _
  unfold HeatDomain.energy
  rw [← (motion_preserves f.symm).integral_comp f.symm.toHomeomorph.measurableEmbedding
    (fun y => ∑ i : Fin d, (fderiv ℝ u y (EuclideanSpace.single i 1)) ^ 2)]
  apply integral_congr_ae
  filter_upwards with x
  have he := ((hu.differentiable (by simp) (f.symm x)).hasFDerivAt.comp x (hdf x)).fderiv
  change (∑ i : Fin d, (fderiv ℝ (u ∘ f.symm) x (EuclideanSpace.single i 1))^2) =
    ∑ i : Fin d, (fderiv ℝ u (f.symm x) (EuclideanSpace.single i 1))^2
  rw [grad_sq,grad_sq,he,op_norm]

lemma integral (f : X d ≃ᵢ X d) (u : X d → ℝ) :
    (∫ x, push f u x) = ∫ x, u x :=
  (motion_preserves f.symm).integral_comp f.symm.toHomeomorph.measurableEmbedding u

lemma mass (f : X d ≃ᵢ X d) (u : X d → ℝ) :
    HeatDomain.mass (push f u) = HeatDomain.mass u := by
  unfold HeatDomain.mass
  change (∫ x : X d, (u (f.symm x)) ^ 2) = ∫ x : X d, (u x)^2
  exact (motion_preserves f.symm).integral_comp f.symm.toHomeomorph.measurableEmbedding
    (fun x => (u x) ^ 2)

lemma upper (f : X d ≃ᵢ X d) (j : ℕ) :
    HeatDomain.dirichletUpperBounds U j ⊆ HeatDomain.dirichletUpperBounds (f '' U) j := by
  rintro a ⟨V,hV,hd,hb⟩
  refine ⟨V.map (push f).toLinearMap,?_, ((push f).finrank_map_eq V).trans hd,?_⟩
  · rintro _ ⟨v,hv,rfl⟩
    exact preserved f (hV hv)
  · rintro _ ⟨v,hv,rfl⟩
    change HeatDomain.energy (push f v) ≤ a * HeatDomain.mass (push f v)
    rw [energy f (hV hv).1,mass]
    exact hb v hv

lemma undo (f : X d ≃ᵢ X d) (U : Set (X d)) : f.symm '' (f '' U) = U := by
  rw [image_image]
  simp

theorem count (d : ℕ) : RigidCounts d := by
  intro f U _ _ E
  have hu (j : ℕ) : HeatDomain.dirichletUpperBounds U j =
      HeatDomain.dirichletUpperBounds (f '' U) j := by
    have h := upper (U := f '' U) f.symm j
    rw [undo] at h
    exact Subset.antisymm (upper f j) h
  simp only [N, HeatDomain.count, image_eq_empty, HeatDomain.eigenvalue, hu]

lemma quotient (f : X d ≃ᵢ X d) :
    (fun u : X d → ℝ => (∫ x, u x)^2 / HeatDomain.energy u) ''
        (HeatDomain.testFunctions U : Set (X d → ℝ)) ⊆
      (fun v : X d → ℝ => (∫ x, v x)^2 / HeatDomain.energy v) ''
        (HeatDomain.testFunctions (f '' U) : Set (X d → ℝ)) := by
  rintro _ ⟨u,hu,rfl⟩
  refine ⟨push f u, preserved f hu, ?_⟩
  change (∫ x, push f u x)^2 / HeatDomain.energy (push f u) = _
  rw [integral,energy f hu.1]

theorem torsion (d : ℕ) : RigidTorsion d := by
  intro f U _ _
  have h := quotient (U := f '' U) f.symm
  rw [undo] at h
  exact congrArg sSup (Subset.antisymm h (quotient f))

end Motion
end Packing
