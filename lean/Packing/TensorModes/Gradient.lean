-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.20 - Split the physical gradient and differentiate rescaled compact horizontal slices.
module
public import Packing.Core
public import Packing.TensorModes.Parseval

@[expose] public noncomputable section
open MeasureTheory Set Filter
open scoped InnerProductSpace ComplexConjugate Topology ContDiff ENNReal
namespace Packing.TensorModes
open Packing.Product
variable {n r : ℕ}

attribute [local instance] torVol torProb

variable (P : Drum n r)

def component (i : Fin (n+r)) : G P →L[ℂ] H P :=
  (EuclideanSpace.proj i).compLpL 2 (volume.restrict (rect P))

theorem component_ae (i : Fin (n+r)) (g : G P) :
    ∀ᵐ x ∂volume.restrict (rect P), component P i g x = g x i :=
  (EuclideanSpace.proj i : Shell.Trial (n+r) →L[ℂ] ℂ).coeFn_compLpL g

theorem split_grad (g : G P) :
    (∑ i : Fin n, ‖component P (Fin.castAdd r i) g‖^2) +
    (∑ j : Fin r, ‖component P (Fin.natAdd n j) g‖^2) = ‖g‖^2 := by
  rw [← Fin.sum_univ_add (fun i => ‖component P i g‖^2)]
  simp_rw [← norm_l2]
  rw [← integral_finsetSum _ (fun i _ => (Lp.memLp (component P i g)).norm.integrable_sq)]
  apply integral_congr_ae
  filter_upwards [ae_all_iff.mpr (fun i => component_ae P i g)] with x hx
  simp only [hx,PiLp.norm_sq_eq_of_L2]

open HeatDomain

def insertX (r : ℕ) : X n →L[ℝ] X (n+r) where
  toFun x := Product.join x (0 : Fin r → ℝ)
  map_add' := by
    intro x y
    ext i
    refine Fin.addCases ?_ ?_ i <;> intro j <;> simp [Product.join]
  map_smul' := by
    intro a x
    ext i
    refine Fin.addCases ?_ ?_ i <;> intro j <;> simp [Product.join]
  cont := by
    unfold Product.join
    apply (PiLp.continuous_toLp 2 _).comp
    apply continuous_pi
    intro i
    refine Fin.addCases ?_ ?_ i <;> intro j <;> simp <;> fun_prop

theorem cross_ne (i : Fin n) (j : Fin r) : Fin.castAdd r i ≠ Fin.natAdd n j := by
  intro h
  have he := congrArg Fin.val h
  simp at he
  omega

theorem insertX_single (i : Fin n) : insertX r (EuclideanSpace.single i 1) =
    EuclideanSpace.single (Fin.castAdd r i) 1 := by
  ext j
  change Product.join _ _ j = _
  refine Fin.addCases ?_ ?_ j <;> intro l <;>
    simp [Product.join,Pi.single_apply,(cross_ne i _).symm]

theorem affine_pull (y : Fin r → ℝ) :
    (fun x => P.pull x y) =
    fun x => (P.k⁻¹ • (insertX r : X n →L[ℝ] _)) x + P.pull 0 y := by
  ext x j
  refine Fin.addCases ?_ ?_ j <;> intro i <;>
    simp [Drum.pull,insertX,Product.join]

theorem pull_diff (y : Fin r → ℝ) :
    ContDiff ℝ ∞ (fun x => P.pull x y) := by
  rw [affine_pull]
  exact (ContinuousLinearMap.contDiff _).add contDiff_const

def slice (u : testFunctions P.F) (y : Fin r → ℝ) : testFunctions P.base := by
  have hs : tsupport (fun x => u.val (P.pull x y)) ⊆ P.base := by
    have h : tsupport (fun x => u.val (P.pull x y)) ⊆
        (fun x => P.pull x y) ⁻¹' tsupport u.val :=
      closure_minimal (fun _ hx => subset_closure hx)
        (isClosed_tsupport u.val |>.preimage (pull_diff P y).continuous)
    exact fun x hx => (P.pull_inside (u.property.2.2 (h hx))).1
  exact ⟨fun x => u.val (P.pull x y),u.property.1.comp (pull_diff P y),
    (P.baseBound.subset hs).isCompact_closure.of_isClosed_subset
      (isClosed_tsupport _) subset_closure,hs⟩

theorem slice_deriv (u : testFunctions P.F) (y : Fin r → ℝ) (x : X n) (i : Fin n) :
    fderiv ℝ (slice P u y).val x (EuclideanSpace.single i 1) =
      P.k⁻¹ * fderiv ℝ u.val (P.pull x y) (EuclideanSpace.single (Fin.castAdd r i) 1) := by
  have hp : HasFDerivAt (fun x => P.pull x y) (P.k⁻¹ • insertX r) x := by
    rw [affine_pull]
    exact (ContinuousLinearMap.hasFDerivAt _).add_const _
  have hc := ((u.property.1.differentiable (by simp)) (P.pull x y)).hasFDerivAt.comp x hp
  change fderiv ℝ (u.val ∘ (fun x => P.pull x y)) x _ = _
  rw [hc.fderiv,ContinuousLinearMap.comp_apply]
  change fderiv ℝ u.val _ (P.k⁻¹ • insertX r (EuclideanSpace.single i 1)) = _
  rw [insertX_single,map_smul,smul_eq_mul]

end Packing.TensorModes
