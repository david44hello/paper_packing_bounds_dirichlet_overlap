-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Packing.Geometry.Segment
public import Packing.Geometry.Cost

@[expose] public noncomputable section
open MeasureTheory Bornology Filter Set Topology
open scoped Function
namespace Packing

namespace Geometry
open scoped ContDiff
variable {d : ℕ} {A B Q S : Set (X d)} {f u : X d → ℝ} {R : ℝ}

def pairs (A B : Set (X d)) := (volume.restrict A).prod (volume.restrict B)
def along (f : X d → ℝ) (t : ℝ) (p : X d × X d) := f (seg t p.1 p.2)
def speed (f : X d → ℝ) (t : ℝ) (p : X d × X d) :=
  fderiv ℝ f (seg t p.1 p.2) (p.1-p.2)

theorem ae_pair (hA : A ⊆ Q) (hB : B ⊆ Q) (ho : IsOpen Q) :
    ∀ᵐ p ∂pairs A B, p.1 ∈ Q ∧ p.2 ∈ Q := by
  have hu : A ×ˢ B ⊆ Q ×ˢ Q := prod_mono hA hB
  rw [pairs,Measure.prod_restrict]
  exact ae_mono (Measure.restrict_mono hu le_rfl)
    (ae_restrict_mem (ho.measurableSet.prod ho.measurableSet))

theorem speed_cont (hf : ContDiff ℝ 1 f) (t : ℝ) : Continuous (speed f t) :=
  ((hf.continuous_fderiv (by simp)).comp (seg_cont t)).clm_apply
    (continuous_fst.sub continuous_snd)

theorem diff_mean (ho : IsOpen Q) (hb : IsBounded Q)
    (hA : A ⊆ Q) (hB : B ⊆ Q) (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f)
    (hR : ∀ x ∈ Q, ∀ y ∈ Q, ‖x-y‖ ≤ R) (t : ℝ) :
    HasDerivAt (fun s => ∫ p, along f s p ∂pairs A B)
      (∫ p, speed f t p ∂pairs A B) t := by
  obtain ⟨C,hC⟩ := (hs.fderiv ℝ).exists_bound_of_continuous (hf.continuous_fderiv (by simp))
  have hC0 := (norm_nonneg _).trans (hC 0)
  have : IsFiniteMeasure (volume.restrict A) :=
    isFiniteMeasure_restrict.mpr (hb.subset hA).measure_lt_top.ne
  have : IsFiniteMeasure (volume.restrict B) :=
    isFiniteMeasure_restrict.mpr (hb.subset hB).measure_lt_top.ne
  have : IsFiniteMeasure (pairs A B) := by unfold pairs; infer_instance
  have hcont (s : ℝ) : Continuous (along f s) := hf.continuous.comp (seg_cont s)
  have hdiff (p : X d × X d) (s : ℝ) :
      HasDerivAt (fun a => along f a p) (speed f s p) s :=
    ((hf.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt s (seg_deriv _ _ _)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := along f) (F' := speed f) (s := univ) (x₀ := t) (μ := pairs A B)
    (bound := fun _ => C*R) univ_mem
    (Eventually.of_forall fun s => (hcont s).aestronglyMeasurable)
    (bounded_integrable (hb.subset hA) (hb.subset hB) (hcont t))
    (speed_cont hf t).aestronglyMeasurable ?_ (integrable_const _)
    (Eventually.of_forall fun p s _ => hdiff p s)).2
  filter_upwards [ae_pair hA hB ho] with p hp
  intro s _
  exact ((fderiv ℝ f _).le_opNorm _).trans
    ((mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (hR _ hp.1 _ hp.2) hC0))

theorem oscillation (ho : IsOpen Q) (hb : IsBounded Q) (hQ : Convex ℝ Q)
    (hA : A ⊆ Q) (hB : B ⊆ Q) (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f)
    (hR0 : 0 ≤ R) (hR : ∀ x ∈ Q, ∀ y ∈ Q, ‖x-y‖ ≤ R) :
    vol B * (∫ x in A, f x) - vol A * (∫ y in B, f y) ≤
      R * (vol Q * (2^d * ∫ x in Q, ‖fderiv ℝ f x‖)) := by
  have hd := diff_mean ho hb hA hB hf hs hR
  obtain ⟨t,ht,ht'⟩ := exists_hasDerivAt_eq_slope _ _ zero_lt_one
    (continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt).continuousOn
    (fun t _ => hd t)
  have hi (t : ℝ) : Integrable (along f t) (pairs A B) :=
    bounded_integrable (hb.subset hA) (hb.subset hB) (hf.continuous.comp (seg_cont t))
  have h₁ : (∫ p, along f 1 p ∂pairs A B) = vol B * ∫ x in A, f x := by
    rw [pairs, integral_prod _ (hi 1)]
    simp [along,seg,Measure.real,smul_eq_mul,vol,integral_const_mul]
  have h₀ : (∫ p, along f 0 p ∂pairs A B) = vol A * ∫ x in B, f x := by
    rw [pairs, integral_prod_symm _ (hi 0)]
    simp [along,seg,Measure.real,smul_eq_mul,vol,integral_const_mul]
  rw [h₁,h₀,sub_zero,div_one] at ht'
  rw [← ht']
  have hc := (hf.continuous_fderiv (by simp)).norm
  have hseg := segment_mean ho hb hQ hA hB hc (fun _ => norm_nonneg _) (t := t)
    ⟨ht.1.le,ht.2.le⟩
  have hle := mul_le_mul_of_nonneg_left hseg hR0
  rw [← integral_const_mul] at hle
  refine le_trans ?_ hle
  apply integral_mono_ae
    (bounded_integrable (hb.subset hA) (hb.subset hB) (speed_cont hf t))
    (bounded_integrable (hb.subset hA) (hb.subset hB)
      (continuous_const.mul (hc.comp (seg_cont t))))
  filter_upwards [ae_pair hA hB ho] with p hp
  unfold speed
  refine (le_trans (le_abs_self _) ((fderiv ℝ f _).le_opNorm _)).trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (hR _ hp.1 _ hp.2) (norm_nonneg _)

end Geometry
end Packing
