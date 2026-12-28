-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Split Euclidean measure, smooth tests and the Laplacian into the two coordinate blocks.
module
public import Packing.Core
public import Packing.Base
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

@[expose] public noncomputable section
open MeasureTheory Bornology Filter Set Topology
open scoped RealInnerProductSpace ContDiff
open InnerProductSpace Laplacian
namespace Packing.ProductLimit
open Classical TauCeti
open HeatDomain (testFunctions)

variable {n r d : ℕ} {B : Set (X n)} {R : ℝ}

def splitX (n r : ℕ) : X (n+r) ≃L[ℝ] X n × X r := EuclideanSpace.finAddEquivProd

def glue (x : X n) (y : X r) := (splitX n r).symm (x,y)

@[simp] theorem split_glue (x : X n) (y : X r) : splitX n r (glue x y) = (x,y) :=
  (splitX n r).apply_symm_apply _

theorem split_fst (z : X (n+r)) (i : Fin n) : (splitX n r z).1 i = z (Fin.castAdd r i) := rfl

theorem split_snd (z : X (n+r)) (i : Fin r) : (splitX n r z).2 i = z (Fin.natAdd n i) := rfl

theorem split_volume (n r : ℕ) :
    MeasurePreserving (splitX n r) volume (volume.prod volume) := by
  have h₁ := volume_preserving_arrowCongr' (finSumFinEquiv (m := n) (n := r)).symm
    (MeasurableEquiv.refl ℝ) (MeasurePreserving.id _)
  have h₂ := volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin n ⊕ Fin r => ℝ)
  have h₃ := (PiLp.volume_preserving_toLp (Fin n)).prod (PiLp.volume_preserving_toLp (Fin r))
  exact h₃.comp (h₂.comp (h₁.comp (PiLp.volume_preserving_ofLp _)))

abbrev boxMeasure (B : Set (X n)) (r : ℕ) (R : ℝ) :=
  (volume.restrict B).prod (volume.restrict (cube r R))

theorem split_restricted (ho : IsOpen B) (r : ℕ) (R : ℝ) :
    MeasurePreserving (splitX n r) (volume.restrict (productBox B r R)) (boxMeasure B r R) := by
  rw [boxMeasure, Measure.prod_restrict]
  exact (split_volume n r).restrict_preimage (ho.measurableSet.prod (cube_open r R).measurableSet)

theorem glue_restricted (ho : IsOpen B) (r : ℕ) (R : ℝ) :
    MeasurePreserving (splitX n r).symm (boxMeasure B r R) (volume.restrict (productBox B r R)) :=
  MeasurePreserving.symm (splitX n r).toHomeomorph.toMeasurableEquiv (split_restricted ho r R)

theorem slice_test {U : Set (X d)} {u : X d → ℝ} (hu : u ∈ testFunctions U)
    (g : X n → X d) (p : X d → X n) (hg : ContDiff ℝ ∞ g) (hp : Continuous p)
    (hi : Function.LeftInverse p g) (hm : MapsTo p U B) :
    (fun x => u (g x)) ∈ testFunctions B := by
  have h : tsupport (fun x => u (g x)) ⊆ p '' tsupport u := by
    apply closure_minimal _ (hu.2.1.image hp).isClosed
    intro x hx
    exact ⟨g x, subset_tsupport _ (show g x ∈ Function.support u from hx), hi x⟩
  refine ⟨hu.1.comp hg, (hu.2.1.image hp).of_isClosed_subset (isClosed_tsupport _) h, ?_⟩
  exact h.trans (image_subset_iff.mpr (fun _ hx => hm (hu.2.2 hx)))

variable {u : X (n+r) → ℝ}

theorem fst_test (hu : u ∈ testFunctions (productBox B r R)) (y : X r) :
    (fun x => u (glue x y)) ∈ testFunctions B :=
  slice_test hu _ (fun z => (splitX n r z).1)
    ((splitX n r).symm.contDiff.comp (contDiff_id.prodMk contDiff_const))
    (splitX n r).continuous.fst (fun x => by simp) (fun _ h => h.1)

theorem snd_test (hu : u ∈ testFunctions (productBox B r R)) (x : X n) :
    (fun y => u (glue x y)) ∈ testFunctions (cube r R) :=
  slice_test hu _ (fun z => (splitX n r z).2)
    ((splitX n r).symm.contDiff.comp (contDiff_const.prodMk contDiff_id))
    (splitX n r).continuous.snd (fun y => by simp) (fun _ h => h.2)

theorem glue_left (i : Fin n) :
    glue (EuclideanSpace.single i 1) (0 : X r) = EuclideanSpace.single (Fin.castAdd r i) 1 := by
  apply (splitX n r).injective
  rw [split_glue]
  apply Prod.ext
  · ext j
    simp [split_fst]
  · ext j
    simp [split_snd, Fin.ext_iff]
    omega

theorem glue_right (i : Fin r) :
    glue (0 : X n) (EuclideanSpace.single i 1) = EuclideanSpace.single (Fin.natAdd n i) 1 := by
  apply (splitX n r).injective
  rw [split_glue]
  apply Prod.ext
  · ext j
    simp [split_fst, Fin.ext_iff]
    omega
  · ext j
    simp [split_snd]

def deriv2 {m : ℕ} (u : X m → ℝ) (v z : X m) :=
  fderiv ℝ (fun x => fderiv ℝ u x v) z v

theorem deriv2_cont {m : ℕ} {f : X m → ℝ} (hf : ContDiff ℝ ∞ f) (v : X m) :
    Continuous (deriv2 f v) := by
  have h : ContDiff ℝ ∞ (fun z => fderiv ℝ f z v) :=
    (hf.fderiv_right (by simp)).clm_apply contDiff_const
  exact (h.continuous_fderiv (by simp)).clm_apply continuous_const

theorem lap_eq {m : ℕ} {f : X m → ℝ} (hf : ContDiff ℝ ∞ f) (z : X m) :
    Δ f z = ∑ i : Fin m, deriv2 f (EuclideanSpace.single i 1) z := by
  rw [laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin m) ℝ)
    ((hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) z)]
  simp only [EuclideanSpace.basisFun_apply, deriv2]

theorem deriv2_comp {m : ℕ} {g : X m → X (n+r)} {A : X m →L[ℝ] X (n+r)}
    (hu : ContDiff ℝ ∞ u) (hg : ∀ z, HasFDerivAt g A z) (v z : X m) :
    deriv2 (fun x => u (g x)) v z = deriv2 u (A v) (g z) := by
  have he (x) : fderiv ℝ (fun x => u (g x)) x v = fderiv ℝ u (g x) (A v) := by
    rw [show fderiv ℝ (fun x => u (g x)) x = _ from
      (((hu.differentiable (by simp) (g x)).hasFDerivAt).comp x (hg x)).fderiv]
    rfl
  have hd : ContDiff ℝ ∞ (fun w => fderiv ℝ u w (A v)) :=
    (hu.fderiv_right (by simp)).clm_apply contDiff_const
  unfold deriv2
  simp_rw [he]
  exact congrArg (fun L : X m →L[ℝ] ℝ => L v)
    (((hd.differentiable (by simp) (g z)).hasFDerivAt).comp z (hg z)).fderiv

set_option synthInstance.maxHeartbeats 80000 in
theorem lap_fst (hu : ContDiff ℝ ∞ u) (x : X n) (y : X r) :
    Δ (fun z => u (glue z y)) x =
      ∑ i : Fin n, deriv2 u (EuclideanSpace.single (Fin.castAdd r i) 1) (glue x y) := by
  rw [lap_eq (f := fun z => u (glue z y))
    (hu.comp ((splitX n r).symm.contDiff.comp (contDiff_id.prodMk contDiff_const)))]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (deriv2_comp (g := fun z => glue z y) (A := (splitX n r).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inl ℝ (X n) (X r))) hu
    (fun z => (splitX n r).symm.toContinuousLinearMap.hasFDerivAt.comp z
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) z y)) (EuclideanSpace.single i 1) x).trans
    (congrArg (fun v => deriv2 u v (glue x y)) (glue_left i))

set_option synthInstance.maxHeartbeats 80000 in
theorem lap_snd (hu : ContDiff ℝ ∞ u) (x : X n) (y : X r) :
    Δ (fun z => u (glue x z)) y =
      ∑ i : Fin r, deriv2 u (EuclideanSpace.single (Fin.natAdd n i) 1) (glue x y) := by
  rw [lap_eq (f := fun z => u (glue x z))
    (hu.comp ((splitX n r).symm.contDiff.comp (contDiff_const.prodMk contDiff_id)))]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (deriv2_comp (g := fun z => glue x z) (A := (splitX n r).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inr ℝ (X n) (X r))) hu
    (fun z => (splitX n r).symm.toContinuousLinearMap.hasFDerivAt.comp z
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) x z)) (EuclideanSpace.single i 1) y).trans
    (congrArg (fun v => deriv2 u v (glue x y)) (glue_right i))

theorem lap_split (hu : ContDiff ℝ ∞ u) (x : X n) (y : X r) :
    Δ u (glue x y) = Δ (fun z => u (glue z y)) x + Δ (fun z => u (glue x z)) y := by
  rw [lap_eq hu, Fin.sum_univ_add, lap_fst hu, lap_snd hu]

end Packing.ProductLimit
