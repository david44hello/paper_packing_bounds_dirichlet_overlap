-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Integrate weighted squares of evaluations and Euclidean derivatives on the smooth core.
module
public import Packing.Core
public import Packing.Exterior.MinMax

@[expose] public noncomputable section
open MeasureTheory Set Metric Filter Topology
open scoped ContDiff ENNReal
namespace Packing.Exterior
open Stability
variable {d : ℕ} {F : Set (X d)} {u U : X d → ℝ} {M : ℝ}

def gradSq (u : X d → ℝ) (x : X d) : ℝ :=
  ∑ i : Fin d, (fderiv ℝ u x (EuclideanSpace.single i 1)) ^ 2

theorem grad_nonneg (u : X d → ℝ) (x : X d) : 0 ≤ gradSq u x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem grad_cont (hu : ContDiff ℝ ∞ u) : Continuous (gradSq u) :=
  continuous_finsetSum _ fun _ _ =>
    ((hu.continuous_fderiv (by simp)).clm_apply continuous_const).pow 2

theorem int_partial (hu : u ∈ HeatDomain.testFunctions F) (v : X d) :
    Integrable (fun x => (fderiv ℝ u x v) ^ 2) :=
  (show Continuous (fun x => (fderiv ℝ u x v) ^ 2) from
    ((hu.1.continuous_fderiv (by simp)).clm_apply continuous_const).pow 2).integrable_of_hasCompactSupport
      ((hu.2.1.fderiv_apply ℝ v).comp_left (g := fun z : ℝ => z ^ 2) (by simp))

theorem int_grad (hu : u ∈ HeatDomain.testFunctions F) : Integrable (gradSq u) :=
  integrable_finsetSum _ fun _ _ => int_partial hu _

theorem int_sq (hu : u ∈ HeatDomain.testFunctions F) :
    Integrable (fun x => u x ^ 2) :=
  (show Continuous (fun x => u x ^ 2) from hu.1.continuous.pow 2).integrable_of_hasCompactSupport
    (hu.2.1.comp_left (g := fun z : ℝ => z ^ 2) (by simp))

theorem int_weight (hU : Potential F U M) {G : Set (X d)} (hu : u ∈ HeatDomain.testFunctions G) :
    IntegrableOn (fun x => U x * u x ^ 2) F := by
  refine ((int_sq hu).const_mul M).integrableOn.mono'
    (hU.1.mul (int_sq hu).integrableOn.aestronglyMeasurable) ?_
  filter_upwards [hU.2] with x hx
  rw [Real.norm_of_nonneg (mul_nonneg hx.1 (sq_nonneg (u x)))]
  exact mul_le_mul_of_nonneg_right hx.2 (sq_nonneg _)

theorem int_pot (hb : Bornology.IsBounded F) (hU : Potential F U M) : IntegrableOn U F := by
  refine (integrableOn_const (C := M) hb.measure_lt_top.ne).mono' hU.1 ?_
  filter_upwards [hU.2] with x hx
  exact (Real.norm_of_nonneg hx.1).le.trans hx.2

theorem sub_pot {G : Set (X d)} (hU : Potential F U M) (h : G ⊆ F) : Potential G U M :=
  ⟨hU.1.mono_measure (Measure.restrict_mono h le_rfl),
    ae_mono (Measure.restrict_mono h le_rfl) hU.2⟩

theorem add_pot {V : X d → ℝ} {B : ℝ} (hU : Potential F U M) (hV : Potential F V B) :
    Potential F (U + V) (M+B) := by
  refine ⟨hU.1.add hV.1, ?_⟩
  filter_upwards [hU.2, hV.2] with x hu hv
  exact ⟨add_nonneg hu.1 hv.1, add_le_add hu.2 hv.2⟩

open QuadraticMap in
private theorem int_form {W : Type} [AddCommGroup W] [Module ℝ W] (μ : Measure (X d))
    (l : X d → W →ₗ[ℝ] ℝ) (g : X d → ℝ)
    (hi : ∀ u, Integrable (fun x => g x * (l x u) ^ 2) μ) :
    ∃ Q : QuadraticForm ℝ W, ∀ u, Q u = ∫ x, g x * (l x u) ^ 2 ∂μ := by
  let f (u : W) (x : X d) := g x * (l x u) ^ 2
  let q (u : W) := ∫ x, f u x ∂μ
  have hf (u) : Integrable (f u) μ := hi u
  have hp (u v : W) : polar q u v = ∫ x, (f (u+v) x - f u x - f v x) ∂μ := by
    rw [integral_sub ((hf (u+v)).sub' (hf u)) (hf v), integral_sub (hf (u+v)) (hf u)]
    rfl
  refine ⟨QuadraticMap.ofPolar q ?_ ?_ ?_, fun _ => rfl⟩
  · intro a u
    unfold q
    rw [smul_eq_mul, ← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by simp [f, smul_eq_mul]; ring
  · intro u v w
    rw [hp, hp, hp, ← integral_add (((hf (u+w)).sub' (hf u)).sub' (hf w))
      (((hf (v+w)).sub' (hf v)).sub' (hf w))]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by simp [f]; ring
  · intro a u v
    rw [hp, hp, smul_eq_mul, ← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by simp [f, smul_eq_mul]; ring

theorem form_quad (hU : Potential F U M) (E : ℝ) :
    ∃ Q : QuadraticForm ℝ (HeatDomain.testFunctions F), ∀ u, Q u = form F U E u.val := by
  let W := HeatDomain.testFunctions F
  let ev (x : X d) : W →ₗ[ℝ] ℝ := (LinearMap.proj x).comp W.subtype
  let der (i : Fin d) (x : X d) : W →ₗ[ℝ] ℝ :=
    { toFun := fun u => fderiv ℝ u.val x (EuclideanSpace.single i 1)
      map_add' := by
        intro u v
        rw [Submodule.coe_add, fderiv_add (u.property.1.differentiable (by simp) x)
          (v.property.1.differentiable (by simp) x)]
        rfl
      map_smul' := by
        intro a u
        rw [Submodule.coe_smul_of_tower, fderiv_const_smul (u.property.1.differentiable (by simp) x)]
        rfl }
  obtain ⟨P,hP⟩ := int_form (volume.restrict F) ev U (fun u => int_weight hU u.property)
  obtain ⟨A,hA⟩ := int_form volume ev (fun _ => 1) (fun u => by
    simp only [one_mul]
    exact int_sq u.property)
  choose D hD using fun i => int_form volume (der i) (fun _ => 1) (fun u => by
    simp only [one_mul]
    exact int_partial u.property _)
  refine ⟨(∑ i, D i) - P - E • A, fun u => ?_⟩
  simp only [sub_apply, sum_apply, smul_apply, smul_eq_mul, hP, hA,
    hD, one_mul, form, HeatDomain.energy, HeatDomain.mass]
  rw [integral_finsetSum _ (fun i _ => int_partial u.property _)]
  rfl

end Packing.Exterior
