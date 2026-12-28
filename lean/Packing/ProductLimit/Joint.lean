-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Transport the product basis and integrate the two slice equations by Fubini.
module
public import Packing.Core
public import Packing.Base
public import Packing.ProductLimit.Green
public import Packing.ProductLimit.Split
public import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Map
public import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreserving.Equiv

@[expose] public noncomputable section
open MeasureTheory Bornology Filter Set Topology
open scoped RealInnerProductSpace ContDiff
open InnerProductSpace Laplacian
namespace Packing.ProductLimit
open Classical TauCeti TauCeti.PDE
open HeatDomain (testFunctions eigenvalue mass energy embedTestsW)

variable {n r : ℕ} {B : Set (X n)} {R : ℝ}

def pull (ho : IsOpen B) (r : ℕ) (R : ℝ) :
    Lp ℝ 2 (boxMeasure B r R) ≃ₗᵢ[ℝ] H (productBox B r R) :=
  Lp.compMeasurePreservingₗᵢEquiv ℝ (split_restricted ho r R) (glue_restricted ho r R)
    (Eventually.of_forall (splitX n r).apply_symm_apply)

theorem pull_ae (ho : IsOpen B) (c : Lp ℝ 2 (boxMeasure B r R)) :
    (fun z => pull ho r R c ((splitX n r).symm z)) =ᵐ[boxMeasure B r R] c := by
  have h := Lp.coeFn_compMeasurePreservingₗᵢEquiv ℝ (split_restricted ho r R)
    (glue_restricted ho r R) (Eventually.of_forall (splitX n r).apply_symm_apply) c
  filter_upwards [(glue_restricted ho r R).quasiMeasurePreserving.ae_eq_comp h] with z hz
  simpa only [pull, Function.comp_apply, ContinuousLinearEquiv.apply_symm_apply] using hz

def paired (ho : IsOpen B) (b : H B) (c : H (cube r R)) : H (productBox B r R) :=
  pull ho r R (Lp.prodMul b c)

theorem paired_integral (ho : IsOpen B) (b : H B) (c : H (cube r R))
    (f : X (n+r) → ℝ) :
    (∫ z in productBox B r R, paired ho b c z * f z) =
      ∫ z, b z.1 * c z.2 * f (glue z.1 z.2) ∂boxMeasure B r R := by
  rw [← (glue_restricted ho r R).integral_comp
    (splitX n r).symm.toHomeomorph.toMeasurableEquiv.measurableEmbedding]
  refine integral_congr_ae ?_
  filter_upwards [(pull_ae ho (r := r) (R := R) (Lp.prodMul b c)).trans
    (Lp.coeFn_prodMul b c)] with z hz
  exact congrArg (· * f (glue z.1 z.2)) hz

theorem joint_integrable (hb : IsBounded B) (b : H B) (c : H (cube r R))
    {f : X n × X r → ℝ} (hf : Continuous f) :
    Integrable (fun z => b z.1 * c z.2 * f z) (boxMeasure B r R) := by
  apply ((Lp.memLp b).mul_prod (Lp.memLp c)).integrable_mul (q := 2)
  rw [Measure.prod_restrict]
  have hk := (hb.prod (cube_bounded r R)).isCompact_closure
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn hf.continuousOn
  have hM : MemLp f 2 (volume.restrict (closure (B ×ˢ cube r R))) := by
    have : IsFiniteMeasure (volume.restrict (closure (B ×ˢ cube r R))) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hk.measure_lt_top⟩
    exact MemLp.of_bound hf.aestronglyMeasurable C
      (ae_restrict_of_forall_mem measurableSet_closure (fun x hx => hC x hx))
  exact hM.mono_measure (Measure.restrict_mono subset_closure le_rfl)

theorem joint_green (ho : IsOpen B) (hb : IsBounded B) {b : H B} {c : H (cube r R)}
    {a t : ℝ} (h₁ : Green B b a) (h₂ : Green (cube r R) c t) :
    Green (productBox B r R) (paired ho b c) (a+t) := by
  intro u hu
  let f : X n × X r → ℝ := fun z => -Δ (fun x => u (glue x z.2)) z.1
  let g : X n × X r → ℝ := fun z => -Δ (fun y => u (glue z.1 y)) z.2
  have hf : Continuous f := by
    simp only [f, lap_fst hu.1]
    exact (continuous_finsetSum _ fun i _ =>
      (deriv2_cont hu.1 _).comp (splitX n r).symm.continuous).neg
  have hg : Continuous g := by
    simp only [g, lap_snd hu.1]
    exact (continuous_finsetSum _ fun i _ =>
      (deriv2_cont hu.1 _).comp (splitX n r).symm.continuous).neg
  have hI := joint_integrable hb b c (f := fun z => u (glue z.1 z.2))
    (hu.1.continuous.comp (splitX n r).symm.continuous)
  rw [paired_integral ho b c (fun z => -Δ u z), paired_integral ho b c u, add_mul]
  have hsum (z : X n × X r) :
      b z.1 * c z.2 * -Δ u (glue z.1 z.2) =
        b z.1 * c z.2 * f z + b z.1 * c z.2 * g z := by
    rw [lap_split hu.1, neg_add, mul_add]
  simp_rw [hsum]
  have i₁ := joint_integrable hb b c hf
  have i₂ := joint_integrable hb b c hg
  rw [integral_add i₁ i₂]
  congr 1
  · rw [integral_prod_symm _ i₁, integral_prod_symm _ hI, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [f]
    simp_rw [mul_comm (b _) (c y), mul_assoc, integral_const_mul]
    rw [h₁ _ (fst_test hu y)]
    ring
  · rw [integral_prod _ i₂, integral_prod _ hI, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [g]
    simp_rw [mul_assoc, integral_const_mul]
    rw [h₂ _ (snd_test hu x)]
    ring

end Packing.ProductLimit
