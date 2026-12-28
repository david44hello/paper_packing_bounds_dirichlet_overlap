-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Estimate the translated loss of occupancy by integrating the clipped Dirichlet test.
module
public import Packing.Core
public import Packing.Exterior.Smooth
public import Packing.Geometry.Cost

@[expose] public noncomputable section
open MeasureTheory Set Metric Filter Topology
open scoped ContDiff ENNReal
namespace Packing.Exterior
open Stability
open Packing.Geometry
variable {d : ℕ} {S : Set (X d)} {u : X d → ℝ}

theorem bound_int (hb : Bornology.IsBounded S) {f : X d → ℝ} (hf : Continuous f) :
    IntegrableOn f S :=
  (hf.continuousOn.integrableOn_compact hb.isCompact_closure).mono_set subset_closure

theorem loss_cost (hu : u ∈ HeatDomain.testFunctions S) :
    loss S ≤ HeatDomain.cost S 1 u := by
  refine csInf_le ⟨0, ?_⟩ ⟨u, hu, rfl⟩
  rintro _ ⟨v,_,rfl⟩
  exact add_nonneg (integral_nonneg fun _ => sq_nonneg _)
    (mul_nonneg zero_le_one (integral_nonneg fun x => grad_nonneg v x))

private theorem deriv_translate (hb : Bornology.IsBounded S)
    (hu : u ∈ HeatDomain.testFunctions S) (z : X d) (t : ℝ) :
    HasDerivAt (fun s : ℝ => ∫ x in S, clipped u (x + s • z))
      (∫ x in S, fderiv ℝ (clipped u) (x + t • z) z) t := by
  have hf := clipped_diff hu
  have hs : HasCompactSupport (clipped u) :=
    hu.2.1.comp_left (g := fun a : ℝ => 1 - (1-a)^2) (by simp)
  have hc := hf.continuous_fderiv (by simp)
  obtain ⟨C,hC⟩ := (hs.fderiv ℝ).exists_bound_of_continuous hc
  let A (s : ℝ) (x : X d) := clipped u (x + s • z)
  let D (s : ℝ) (x : X d) := fderiv ℝ (clipped u) (x + s • z) z
  have hA (s) : Continuous (A s) := hf.continuous.comp (continuous_id.add continuous_const)
  have hD (s) : Continuous (D s) :=
    (hc.comp (continuous_id.add continuous_const)).clm_apply continuous_const
  have hd (x : X d) (s : ℝ) : HasDerivAt (fun a => A a x) (D s x) s := by
    have hh : HasDerivAt (fun a : ℝ => x + a • z) z s := by
      simpa using ((hasDerivAt_id' s).smul_const z).const_add x
    exact ((hf.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt s hh
  have hle (x : X d) (s : ℝ) : ‖D s x‖ ≤ C * ‖z‖ :=
    ((fderiv ℝ (clipped u) (x + s • z)).le_opNorm z).trans
      (mul_le_mul_of_nonneg_right (hC _) (norm_nonneg z))
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := A) (F' := D)
    (bound := fun _ => C * ‖z‖) (x₀ := t) (s := univ) (μ := volume.restrict S) univ_mem
    (Eventually.of_forall fun s => (hA s).aestronglyMeasurable)
    (bound_int hb (hA t)) (hD t).aestronglyMeasurable (Eventually.of_forall fun x s _ => hle x s)
    (integrableOn_const hb.measure_lt_top.ne) (Eventually.of_forall fun x s _ => hd x s)).2

private theorem translate_clipped (ho : IsOpen S) (hb : Bornology.IsBounded S)
    (hu : u ∈ HeatDomain.testFunctions S) (z : X d) :
    (∫ x in S, clipped u x) - (∫ x in S, clipped u (x-z)) ≤
      ‖z‖ * HeatDomain.cost S 1 u := by
  obtain ⟨t, _, ht⟩ := exists_hasDerivAt_eq_slope _ _ (by norm_num : (-1 : ℝ) < 0)
    (show Continuous (fun s : ℝ => ∫ x in S, clipped u (x + s • z)) from
      continuous_iff_continuousAt.mpr (fun s => (deriv_translate hb hu z s).continuousAt)).continuousOn
    (fun s _ => deriv_translate hb hu z s)
  simp only [zero_smul, add_zero, neg_one_smul, ← sub_eq_add_neg, sub_neg_eq_add,
    zero_add, div_one] at ht
  rw [← ht, cost_eq ho hb hu, ← integral_add_right_eq_self (density S u) (t • z),
    ← integral_const_mul]
  have hi := ((density_integrable ho hb hu).comp_add_right (t • z)).const_mul ‖z‖
  apply le_trans (le_abs_self _)
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hi.integrableOn ?_).trans
    (setIntegral_le_integral hi (Eventually.of_forall fun x => mul_nonneg (norm_nonneg _) (density_nonneg _ _ _)))
  refine Eventually.of_forall fun x => ?_
  exact ((fderiv ℝ (clipped u) (x+t • z)).le_opNorm z).trans
    ((mul_le_mul_of_nonneg_right (derivative_bound hu _) (norm_nonneg z)).trans_eq (mul_comm _ _))

theorem translate_chi (ho : IsOpen S) (hb : Bornology.IsBounded S) (z : X d) :
    vol S - (∫ x in S, chi S (x-z)) ≤ (1 + ‖z‖) * loss S := by
  have hp : 0 < 1 + ‖z‖ := by positivity
  rw [← div_le_iff₀' hp]
  refine le_csInf ⟨_, 0, (HeatDomain.testFunctions S).zero_mem, rfl⟩ ?_
  rintro _ ⟨u,hu,rfl⟩
  rw [div_le_iff₀' hp, add_mul, one_mul]
  have hf := (clipped_diff hu).continuous
  have ha : vol S - (∫ x in S, clipped u x) ≤ HeatDomain.cost S 1 u := by
    have h1 : vol S = ∫ _ : X d in S, (1 : ℝ) := by simp [vol,measureReal_def]
    rw [h1, ← integral_sub (integrableOn_const hb.measure_lt_top.ne) (bound_int hb hf)]
    have he : (fun x => 1 - clipped u x) = fun x => (1 - u x)^2 := by
      ext x
      simp [clipped]
    rw [he, HeatDomain.cost, one_mul]
    exact le_add_of_nonneg_right (integral_nonneg fun x => grad_nonneg u x)
  have haz : (∫ x in S, clipped u (x-z)) ≤ ∫ x in S, chi S (x-z) := by
    refine integral_mono (bound_int hb (hf.comp (continuous_id.sub continuous_const)))
      ((chi_int ho hb).comp_sub_right z).integrableOn fun x => ?_
    by_cases hx : x-z ∈ S
    · simp [chi, hx, clipped, sq_nonneg]
    · change clipped u (x-z) ≤ chi S (x-z)
      rw [(off hu hx).eq_of_nhds, chi, indicator_of_notMem hx]
      exact le_rfl
  linarith only [ha,haz,translate_clipped ho hb hu z]

end Packing.Exterior
