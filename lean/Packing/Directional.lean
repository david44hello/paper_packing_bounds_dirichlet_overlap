-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Packing.Tent

@[expose] public noncomputable section
open MeasureTheory Bornology Filter Set Topology
open scoped Function
namespace Packing

open scoped ContDiff
namespace Lines
variable {d : ℕ} {U : Set (X d)} {e x : X d} {s : ℝ}

theorem along_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : X d → E} (hf : ContDiff ℝ 1 f) (e x : X d) (t : ℝ) :
    deriv (fun r : ℝ => f (x+r • e)) t = fderiv ℝ f (x+t • e) e := by
  have h : HasDerivAt (fun r : ℝ => x+r • e) e t := by
    simpa using ((hasDerivAt_id' t).smul_const e).const_add x
  exact (((hf.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt t h).deriv

theorem along_diff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : X d → E} (hf : ContDiff ℝ 1 f) (e x : X d) :
    ContDiff ℝ 1 (fun r : ℝ => f (x+r • e)) :=
  hf.comp (by fun_prop : ContDiff ℝ 1 (fun r : ℝ => x+r • e))

theorem full_pair (ho : IsOpen U) (hb : IsBounded U) (he : ‖e‖ = 1)
    {v : X d → ℝ} (hv : v ∈ HeatDomain.testFunctions U) :
    (∫ x in U, full U e x • fderiv ℝ v x e) = -(∫ x in U, v x) := by
  have hd : ContDiff ℝ 1 v := hv.1.of_le (by simp)
  have hc : Continuous (fun x => fderiv ℝ v x e) :=
    (hd.continuous_fderiv (by simp)).clm_apply continuous_const
  have hi := (full_control ho hb he).smul ho hb hc
  have hm : Measurable (fun x => full U e x • fderiv ℝ v x e) :=
    (full_control ho hb he).meas.smul hc.measurable
  rw [chord_average ho hb he hm hi,chord_average ho hb he hd.continuous.measurable
    (hd.continuous.continuousOn.integrableOn_compact hb.isCompact_closure |>.mono_set subset_closure),
    ← integral_neg]
  apply setIntegral_congr_fun ho.measurableSet
  intro x hx
  dsimp only
  have hn := endpoints ho hb he hx
  have hv0 : v (x + right U e x • e) = 0 := by
    by_contra h
    exact end_not_mem ho hb he hx (hv.2.2 (subset_closure
      (show x + right U e x • e ∈ Function.support v from h)))
  have h := linear_parts (hn.1.trans hn.2) _ (along_diff hd e x) hv0
  rw [← fiber_eq ho hb he] at h
  rw [← smul_neg, ← h]
  apply congrArg
  apply setIntegral_congr_fun (fiber_open ho e x).measurableSet
  intro t ht
  dsimp only
  rw [full_along ho hb he ht,along_deriv hd e x,smul_eq_mul]

theorem cut_pair (ho : IsOpen U) (hb : IsBounded U) (he : ‖e‖ = 1) (hs : 0 < s)
    (v : X d → ℂ) (hv : ContDiff ℝ 1 v) :
    (∫ x in U, cut U e s x • fderiv ℝ v x e) = -(∫ x in U, slope U e s x • v x) := by
  have hc : Continuous (fun x => fderiv ℝ v x e) :=
    (hv.continuous_fderiv (by simp)).clm_apply continuous_const
  have h₁ := cut_control ho hb he hs
  have h₂ := slope_control ho hb he hs
  have hm : Measurable (fun x => cut U e s x • fderiv ℝ v x e) := h₁.meas.smul hc.measurable
  have hm' : Measurable (fun x => slope U e s x • v x) := h₂.meas.smul hv.continuous.measurable
  rw [chord_average ho hb he hm (h₁.smul ho hb hc),
    chord_average ho hb he hm' (h₂.smul ho hb hv.continuous),← integral_neg]
  apply setIntegral_congr_fun ho.measurableSet
  intro x hx
  dsimp only
  have hn := endpoints ho hb he hx
  have h := tent_parts (hn.1.trans hn.2) hs _ (along_diff hv e x)
  rw [← fiber_eq ho hb he] at h
  rw [← smul_neg]
  apply congrArg
  refine Eq.trans ?_ (h.trans ?_)
  · apply setIntegral_congr_fun (fiber_open ho e x).measurableSet
    intro t ht
    dsimp only
    rw [cut_along ho hb he ht,along_deriv hv e x]
  · apply congrArg Neg.neg
    apply setIntegral_congr_fun (fiber_open ho e x).measurableSet
    intro t ht
    dsimp only
    rw [slope_along ho hb he ht]

end Lines
end Packing
