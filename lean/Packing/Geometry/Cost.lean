-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Packing.Cubes
public import Packing.Exterior.Covering

@[expose] public noncomputable section
open MeasureTheory Bornology Filter Set Topology
open scoped Function
namespace Packing

namespace Geometry
open scoped ContDiff RealInnerProductSpace
variable {d : ℕ} {S Q : Set (X d)} {u : X d → ℝ}

def grad (u : X d → ℝ) (x : X d) := ∑ i : Fin d,
  (fderiv ℝ u x (EuclideanSpace.single i 1)) ^ 2

def err (S : Set (X d)) (u : X d → ℝ) (x : X d) := S.indicator (fun y => (1-u y)^2) x

def density (S : Set (X d)) (u : X d → ℝ) (x : X d) := err S u x + grad u x

def clipped (u : X d → ℝ) (x : X d) := 1 - (1 - u x)^2

lemma err_nonneg (S : Set (X d)) (u : X d → ℝ) (x : X d) : 0 ≤ err S u x :=
  indicator_nonneg (fun _ _ => sq_nonneg _) _

lemma density_nonneg (S : Set (X d)) (u : X d → ℝ) (x : X d) : 0 ≤ density S u x :=
  add_nonneg (err_nonneg _ _ _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

lemma err_le (S : Set (X d)) (u : X d → ℝ) (x : X d) : err S u x ≤ density S u x :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)

lemma err_integrable (ho : IsOpen S) (hb : IsBounded S) (hu : u ∈ HeatDomain.testFunctions S) :
    Integrable (err S u) := by
  apply (integrable_indicator_iff ho.measurableSet).mpr
  have hc : Continuous (fun x => (1-u x)^2) := (continuous_const.sub hu.1.continuous).pow 2
  exact (hc.continuousOn.integrableOn_compact hb.isCompact_closure).mono_set subset_closure

lemma grad_integrable (hu : u ∈ HeatDomain.testFunctions S) : Integrable (grad u) := by
  apply integrable_finsetSum
  intro i _
  let e : X d := EuclideanSpace.single i 1
  have hc : Continuous (fun x => fderiv ℝ u x e) :=
    (hu.1.continuous_fderiv (by simp)).clm_apply continuous_const
  exact (show Continuous (fun x => (fderiv ℝ u x e)^2) from hc.pow 2).integrable_of_hasCompactSupport
    ((hu.2.1.fderiv_apply ℝ e).comp_left (g := fun a : ℝ => a ^ 2) (by simp))

lemma density_integrable (ho : IsOpen S) (hb : IsBounded S) (hu : u ∈ HeatDomain.testFunctions S) :
    Integrable (density S u) := (err_integrable ho hb hu).add (grad_integrable hu)

lemma cost_eq (ho : IsOpen S) (hb : IsBounded S) (hu : u ∈ HeatDomain.testFunctions S) :
    HeatDomain.cost S 1 u = ∫ x, density S u x := by
  rw [HeatDomain.cost,one_mul]
  unfold density
  rw [integral_add (err_integrable ho hb hu) (grad_integrable hu)]
  unfold err
  rw [integral_indicator ho.measurableSet]
  rfl

lemma clipped_diff (hu : u ∈ HeatDomain.testFunctions S) : ContDiff ℝ 1 (clipped u) :=
  contDiff_const.sub ((contDiff_const.sub (hu.1.of_le (by simp))).pow 2)

lemma off (hu : u ∈ HeatDomain.testFunctions S) {x : X d} (hx : x ∉ S) :
    clipped u =ᶠ[𝓝 x] 0 := by
  have hn : x ∉ tsupport u := fun hh => hx (hu.2.2 hh)
  filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hn] with y hy
  simp [clipped,hy]

lemma norm_grad (x : X d) : ‖fderiv ℝ u x‖ ^ 2 = grad u x := by
  let g := (InnerProductSpace.toDual ℝ (X d)).symm (fderiv ℝ u x)
  have hg (w : X d) : ⟪g,w⟫ = fderiv ℝ u x w := InnerProductSpace.toDual_symm_apply
  have he : ‖g‖ = ‖fderiv ℝ u x‖ := (InnerProductSpace.toDual ℝ (X d)).symm.norm_map _
  rw [← he, EuclideanSpace.norm_sq_eq, grad]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [← hg,EuclideanSpace.inner_single_right,Real.norm_eq_abs]

lemma derivative_bound (hu : u ∈ HeatDomain.testFunctions S) (x : X d) :
    ‖fderiv ℝ (clipped u) x‖ ≤ density S u x := by
  by_cases hx : x ∈ S
  · have h := ((hu.1.differentiable (by simp) x).hasFDerivAt.const_sub 1).pow 2
    have hf : fderiv ℝ (clipped u) x =
        -(2 * (1-u x)) • (-fderiv ℝ u x) := by
      rw [show clipped u = (fun y => 1 - (1-u y)^2) from rfl,(h.const_sub 1).fderiv]
      simp
    rw [hf,norm_smul,norm_neg,norm_neg,norm_mul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ)<2),
      Real.norm_eq_abs,density,err,indicator_of_mem hx,← norm_grad]
    nlinarith [sq_nonneg (|1-u x| - ‖fderiv ℝ u x‖),sq_abs (1-u x)]
  · rw [(off hu hx).fderiv_eq]
    simpa using density_nonneg S u x

end Geometry
end Packing
