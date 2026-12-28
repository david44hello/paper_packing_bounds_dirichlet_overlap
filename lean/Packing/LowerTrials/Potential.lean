-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.20 - Repeat the measurable potential and control its total integral and covering.
module
public import Packing.Core
public import Packing.LowerTrials.Layout
public import Packing.LowerTrials.Assign

@[expose] public noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace Packing.LowerTrials
open Filler
variable {d n K J a : ℕ} {R t γ b A C : ℝ} {Z : Cell d}

variable {P : Places Z R n}

structure RepeatedPotential (P : Places Z R n) (W : Density d A) : Prop where
  support : Function.support W.val ⊆ P.set Z.U
  restrict : ∀ i, ∀ᵐ x ∂volume.restrict Z.U, W.val (P.move i x) = Z.W x

theorem potential (P : Places Z R n) (hZ : Z.Valid A b) (hA : 0 ≤ A) (hb : 1 ≤ b) :
    ∃ W : Density d A, RepeatedPotential P W ∧ (∫ x, W.val x) = n * Z.mass ∧
      ∃ (c : Fin n → Fin Z.boxes → X d) (z : X d → X d),
        Assignment W c z (sideFactor d) b := by
  obtain ⟨v,hs,hv⟩ := representative hZ.toLocal hA hb
  let f (i : Fin n) (x : X d) := v.val ((P.move i).symm x)
  have hs' (i) : Function.support (f i) ⊆ P.move i '' Z.U := fun x hx =>
    ⟨(P.move i).symm x,hs hx,(P.move i).apply_symm_apply x⟩
  have he (i) {x} (hx : x ∈ P.move i '' Z.U) : ∑ j, f j x = f i x := by
    apply Finset.sum_eq_single i
    · intro j _ h
      exact Function.notMem_support.mp fun h' =>
        disjoint_left.mp (P.disjoint h) (image_mono hZ.inner (hs' j h')) (image_mono hZ.inner hx)
    · simp
  have hsupp : Function.support (fun x => ∑ j, f j x) ⊆ P.set Z.U := by
    intro x hx
    by_contra h
    exact hx (Finset.sum_eq_zero fun i _ =>
      Function.notMem_support.mp fun h' => h (mem_iUnion.mpr ⟨i,hs' i h'⟩))
  have hint (i) : Integrable (f i) := (motion_preserves (P.move i).symm).integrable_comp_of_integrable v.int
  let W : Density d A := {
    val := fun x => ∑ j, f j x
    meas := Finset.measurable_fun_sum _ fun j _ =>
      v.meas.comp (P.move j).symm.continuous.measurable
    nonneg := fun x => Finset.sum_nonneg fun _ _ => v.nonneg _
    bound := fun x => by
      by_cases hx : x ∈ P.set Z.U
      · obtain ⟨i,hi⟩ := mem_iUnion.mp hx
        rw [he i hi]
        exact v.bound _
      rw [show ∑ j, f j x = 0 from Function.notMem_support.mp (mt (@hsupp x) hx)]
      exact hA
    int := integrable_finsetSum _ fun i _ => hint i }
  have eq (i) (x) (hx : x ∈ Z.U) : W.val (P.move i x) = v.val x := by
    change (∑ j, f j (P.move i x)) = _
    rw [he i (mem_image_of_mem _ hx)]
    simp [f]
  refine ⟨W, ⟨hsupp, fun i => ?_⟩, ?_, ?_⟩
  · filter_upwards [ae_restrict_mem hZ.op.measurableSet,hv] with x hx hx'
    exact (eq i x hx).trans hx'
  · change (∫ x, ∑ i, f i x) = _
    have hi (i) : (∫ x, f i x) = Z.mass := by
      refine ((motion_preserves (P.move i).symm).integral_comp
        (P.move i).symm.toHomeomorph.measurableEmbedding v.val).trans ?_
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
        (s := Z.U) (f := v.val) (fun x hx => Function.notMem_support.mp (mt (@hs x) hx))]
      exact integral_congr_ae hv
    simp [integral_finsetSum _ (fun i _ => hint i), hi]
  obtain ⟨c,hc⟩ := hZ.cover
  -- Each index selects the exact rotated box intersected with its own copy.
  let box (i : Fin n × Fin Z.boxes) := P.move i.1 '' Z.U ∩
    {x | ∀ j, |(P.move i.1).symm x j - c i.2 j| ≤ b/2}
  have hm (i) : MeasurableSet (box i) := by
    refine ((P.move i.1).toHomeomorph.isOpenMap _ hZ.op).measurableSet.inter ?_
    simp only [ofPred_forall]
    apply MeasurableSet.iInter
    intro j
    have ht : Continuous (fun x => |(P.move i.1).symm x j - c i.2 j|) :=
      ((((EuclideanSpace.proj j).continuous.comp (P.move i.1).symm.continuous).sub
        (continuous_const (y := c i.2 j))).abs)
    exact (isClosed_le ht continuous_const).measurableSet
  obtain ⟨z,hz,ha⟩ := assign (fun i : Fin n × Fin Z.boxes => P.move i.1 (c i.2)) box hm Finset.univ
  refine ⟨fun i j => P.move i (c j), z, hz, ?_⟩
  rw [W.ae]
  have hv' : ∀ᵐ x ∂volume, v.val x ≠ 0 → ∃ j, ∀ k, |x k - c j k| ≤ b/2 := by
    filter_upwards [(ae_restrict_iff' hZ.op.measurableSet).mp (hv.and hc)] with x hx
    intro h
    obtain ⟨he',hcov⟩ := hx (hs h)
    exact hcov (he' ▸ h)
  have hall := ae_all_iff.mpr fun i => (motion_preserves (P.move i).symm).quasiMeasurePreserving.ae hv'
  filter_upwards [hall] with x hx
  intro h
  obtain ⟨i,hi⟩ := mem_iUnion.mp (hsupp h)
  have hvx : f i x ≠ 0 := (he i hi) ▸ (show ∑ j, f j x ≠ 0 from h)
  obtain ⟨j,hj⟩ := hx i hvx
  obtain ⟨⟨k,l⟩,_,⟨_,hs''⟩,heq⟩ := ha x ⟨(i,j),Finset.mem_univ _,hi,hj⟩
  have hd := corner_dist hb (x := (P.move k).symm x) (c := c l) hs''
  refine ⟨⟨k,l,heq⟩,?_⟩
  rw [heq]
  rwa [← (P.move k).dist_eq ((P.move k).symm x) (c l), IsometryEquiv.apply_symm_apply] at hd

end Packing.LowerTrials
