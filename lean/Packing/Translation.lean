-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Packing.Core

@[expose] public noncomputable section
open MeasureTheory Bornology Filter Set Topology
open scoped Function
namespace Packing

namespace Translation
open HeatDomain
open scoped ENNReal ContDiff RealInnerProductSpace
variable {d : ℕ} {K : Set (X d)} {v : X d → ℝ}

private def pd (i : Fin d) (u : X d → ℝ) (x : X d) : ℝ :=
  fderiv ℝ u x (EuclideanSpace.single i 1)

private def gradSq (u : X d → ℝ) (x : X d) : ℝ :=
  ∑ i : Fin d, (pd i u x) ^ 2

private theorem square_int (hv : v ∈ testFunctions univ) :
    Integrable (fun x => (v x) ^ 2) :=
  (show Continuous (fun x => v x ^ 2) from hv.1.continuous.pow 2).integrable_of_hasCompactSupport
    (hv.2.1.comp_left (g := fun a : ℝ => a ^ 2) (by simp))

private theorem grad_int (hv : v ∈ testFunctions univ) : Integrable (gradSq v) := by
  apply integrable_finsetSum
  intro i _
  let e : X d := EuclideanSpace.single i 1
  have hc : Continuous (pd i v) :=
    (ContinuousLinearMap.apply ℝ ℝ e).continuous.comp (hv.1.continuous_fderiv (by simp))
  have hs : HasCompactSupport (pd i v) := hv.2.1.fderiv_apply ℝ e
  exact (show Continuous (fun x => pd i v x ^ 2) from hc.pow 2).integrable_of_hasCompactSupport
    (hs.comp_left (g := fun a : ℝ => a ^ 2) (by simp))

private theorem square_deriv_bound (hv : v ∈ testFunctions univ) (x z : X d) :
    fderiv ℝ (fun y => (v y) ^ 2) x z ≤ (1/2) * (v x) ^ 2 + (2 * ‖z‖ ^ 2) * gradSq v x := by
  let g := (InnerProductSpace.toDual ℝ (X d)).symm (fderiv ℝ v x)
  have hg (w : X d) : ⟪g, w⟫ = fderiv ℝ v x w :=
    InnerProductSpace.toDual_symm_apply
  have he : gradSq v x = ‖g‖ ^ 2 := by
    rw [gradSq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [pd, ← hg, EuclideanSpace.inner_single_right, Real.norm_eq_abs]
  have hd := (hv.1.differentiable (by simp) x).hasFDerivAt
  have hsq : fderiv ℝ (fun y => (v y) ^ 2) x z = 2 * v x * ⟪g, z⟫ := by
    simp only [pow_two, hg]
    change fderiv ℝ (v * v) x z = _
    rw [(hd.mul hd).fderiv]
    simp [smul_eq_mul]
    ring
  rw [hsq, he]
  calc
    _ ≤ 2 * |v x| * |⟪g, z⟫| := by simpa [abs_mul] using le_abs_self (2 * v x * ⟪g, z⟫)
    _ ≤ 2 * |v x| * (‖g‖ * ‖z‖) :=
      mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by positivity)
    _ = ‖z‖ * (2 * |v x| * ‖g‖) := by ring
    _ ≤ _ := by
      nlinarith only [sq_nonneg (|v x| - 2 * ‖z‖ * ‖g‖), sq_abs (v x)]

private theorem deriv_translate (hK : IsCompact K) (hv : v ∈ testFunctions univ)
    (z : X d) (t : ℝ) :
    HasDerivAt (fun s : ℝ => ∫ x in K, v (x + s • z) ^ 2)
      (∫ x in K, fderiv ℝ (fun y => v y ^ 2) (x + t • z) z) t := by
  let f (y : X d) := v y ^ 2
  have hf : ContDiff ℝ (∞ : WithTop ℕ∞) f := hv.1.pow 2
  have hs : HasCompactSupport f := hv.2.1.comp_left (g := fun a : ℝ => a ^ 2) (by simp)
  have hc := hf.continuous_fderiv (by simp)
  obtain ⟨C, hC⟩ := (hs.fderiv ℝ).exists_bound_of_continuous hc
  let F (s : ℝ) (x : X d) := f (x + s • z)
  let G (s : ℝ) (x : X d) := fderiv ℝ f (x + s • z) z
  have hF (s) : Continuous (F s) := hf.continuous.comp (continuous_id.add continuous_const)
  have hG (s) : Continuous (G s) :=
    (hc.comp (continuous_id.add continuous_const)).clm_apply continuous_const
  have hd (x : X d) (s : ℝ) : HasDerivAt (fun a : ℝ => F a x) (G s x) s := by
    have hh : HasDerivAt (fun a : ℝ => x + a • z) z s := by
      simpa using ((hasDerivAt_id' s).smul_const z).const_add x
    exact ((hf.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt s hh
  have hb (x : X d) (s : ℝ) : ‖G s x‖ ≤ C * ‖z‖ :=
    ((fderiv ℝ f (x + s • z)).le_opNorm z).trans
      (mul_le_mul_of_nonneg_right (hC _) (norm_nonneg z))
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := G)
    (bound := fun _ => C * ‖z‖) (x₀ := t) (s := univ) (μ := volume.restrict K) univ_mem
    (Eventually.of_forall fun s => (hF s).aestronglyMeasurable)
    ((hF t).continuousOn.integrableOn_compact hK)
    (hG t).aestronglyMeasurable (Eventually.of_forall fun x s _ => hb x s)
    (integrableOn_const hK.measure_lt_top.ne) (Eventually.of_forall fun x s _ => hd x s)).2

/-- Differentiate the translated squared mass on K. This avoids a Sobolev embedding
and works at the same time in every dimension. -/
theorem translation_estimate (hK : IsCompact K) (hv : v ∈ testFunctions univ)
    (z : X d) :
    (∫ x in K, v x ^ 2) - (∫ x in K, v (x - z) ^ 2) ≤ (1/2) * mass v + (2 * ‖z‖ ^ 2) * energy v := by
  obtain ⟨t, _, ht⟩ := exists_hasDerivAt_eq_slope _ _ (by norm_num : (-1 : ℝ) < 0)
    (show Continuous (fun s : ℝ => ∫ x in K, v (x + s • z) ^ 2) from
      continuous_iff_continuousAt.mpr (fun s => (deriv_translate hK hv z s).continuousAt)).continuousOn
    (fun s _ => deriv_translate hK hv z s)
  simp only [zero_smul, add_zero, neg_one_smul, ← sub_eq_add_neg, sub_neg_eq_add,
    zero_add, div_one] at ht
  rw [← ht]
  let g (x : X d) := (1/2) * v x ^ 2 + (2 * ‖z‖ ^ 2) * gradSq v x
  have hi : Integrable g := ((square_int hv).const_mul _).add ((grad_int hv).const_mul _)
  have hn (x : X d) : 0 ≤ g x :=
    add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have hsq : ContDiff ℝ (∞ : WithTop ℕ∞) (fun y => v y ^ 2) := hv.1.pow 2
  have hs : Continuous (fun x : X d => fderiv ℝ (fun y => v y ^ 2) (x + t • z) z) :=
    ((hsq.continuous_fderiv (by simp)).comp
      (continuous_id.add continuous_const)).clm_apply continuous_const
  calc
    _ ≤ ∫ x in K, g (x + t • z) :=
      integral_mono (hs.continuousOn.integrableOn_compact hK)
        (hi.comp_add_right _).integrableOn (fun _ => square_deriv_bound hv _ _)
    _ ≤ ∫ x, g (x + t • z) :=
      setIntegral_le_integral (hi.comp_add_right _) (ae_of_all _ fun _ => hn _)
    _ = _ := by
      rw [integral_add_right_eq_self g]
      unfold g mass energy
      rw [integral_add ((square_int hv).const_mul _) ((grad_int hv).const_mul _),
        integral_const_mul, integral_const_mul]
      rfl


/-- A translate that misses the open set bounds its Poincaré constant. -/
theorem gap {U : Set (X d)} (z : X d) (hz : ∀ x ∈ U, x - z ∉ U)
    (hv : v ∈ testFunctions U) : mass v ≤ 4 * ‖z‖ ^ 2 * energy v := by
  have hu : v ∈ testFunctions univ := ⟨hv.1, hv.2.1, subset_univ _⟩
  have h := translation_estimate hv.2.1 hu z
  have hs : (∫ x in tsupport v, v x ^ 2) = mass v := by
    rw [← integral_indicator hv.2.1.measurableSet]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ tsupport v
    · exact indicator_of_mem hx _
    · have he : v x = 0 := notMem_tsupport_iff_eventuallyEq.mp hx |>.eq_of_nhds
      simp [indicator_of_notMem hx, he]
  have hz' : (∫ x in tsupport v, v (x - z) ^ 2) = 0 := by
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro x hx
    have he : v (x - z) = 0 := by
      by_contra ha
      exact hz x (hv.2.2 hx) (hv.2.2 (subset_closure (show x - z ∈ Function.support v from ha)))
    simp [he]
  rw [hs, hz'] at h
  linarith

end Translation
end Packing
