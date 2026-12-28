-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Use the same normalized compact convolution for the indicator and the interior cutoffs.
module
public import Packing.Core
public import Packing.Exterior.Forms

@[expose] public noncomputable section
open MeasureTheory Set Metric Filter Topology
open scoped ContDiff ENNReal
namespace Packing.Exterior
open Stability
open scoped Convolution
open ContinuousLinearMap
variable {d : ℕ} {S : Set (X d)} {b : ℝ}

def chi (S : Set (X d)) := S.indicator (fun _ => (1 : ℝ))
def bump (d : ℕ) : ContDiffBump (0 : X d) :=
  ⟨1/16, 1/8, by norm_num, by norm_num⟩
def kernel (d : ℕ) := (bump d).normed volume
def slope (d : ℕ) := ∫ z, ‖fderiv ℝ (kernel d) z‖

theorem kernel_int (d) : Integrable (kernel d) := (bump d).integrable_normed
theorem kernel_one (d) : ∫ x, kernel d x = 1 := (bump d).integral_normed
theorem kernel_nn (x : X d) : 0 ≤ kernel d x := (bump d).nonneg_normed x

theorem kernel_support {x : X d} (h : kernel d x ≠ 0) : ‖x‖ < 1/8 := by
  change x ∈ Function.support ((bump d).normed volume) at h
  rw [ContDiffBump.support_normed_eq, mem_ball, dist_zero_right] at h
  exact h

theorem slope_nn (d) : 0 ≤ slope d := integral_nonneg fun _ => norm_nonneg _

def raw (S : Set (X d)) : X d → ℝ :=
  kernel d ⋆[lsmul ℝ ℝ, volume] chi S

def smooth (S : Set (X d)) (b : ℝ) (x : X d) :=
  raw ((fun z => b • z) ⁻¹' S) (b⁻¹ • x)

theorem chi_int (ho : IsOpen S) (hb : Bornology.IsBounded S) : Integrable (chi S) :=
  (integrableOn_const hb.measure_lt_top.ne).integrable_indicator ho.measurableSet

private theorem scaled_int (ho : IsOpen S) (hb : Bornology.IsBounded S) (hp : 0 < b) :
    Integrable (chi ((fun z => b • z) ⁻¹' S)) := by
  refine chi_int (ho.preimage (show Continuous (fun z : X d => b • z) by fun_prop)) ?_
  obtain ⟨r, hr⟩ := hb.subset_closedBall (0 : X d)
  apply (show Bornology.IsBounded (closedBall (0 : X d) (r / b)) from isBounded_closedBall).subset
  intro x hx
  have h := hr (show b • x ∈ S from hx)
  rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hp.le] at h
  rw [mem_closedBall, dist_zero_right, le_div_iff₀' hp]
  exact h

theorem smooth_diff (ho : IsOpen S) (hb : Bornology.IsBounded S) (hp : 0 < b) :
    ContDiff ℝ ∞ (smooth S b) := by
  have h : ContDiff ℝ ∞ (raw ((fun z => b • z) ⁻¹' S)) :=
    (bump d).hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ)
      (bump d).contDiff_normed (scaled_int ho hb hp).locallyIntegrable
  exact h.comp (show ContDiff ℝ ∞ (fun x : X d => b⁻¹ • x) by fun_prop)

private theorem raw_deriv (hi : Integrable (chi S)) (x : X d) :
    ‖fderiv ℝ (raw S) x‖ ≤ slope d := by
  have hd : ContDiff ℝ 1 (kernel d) := (bump d).contDiff_normed
  have hs : HasCompactSupport (kernel d) := (bump d).hasCompactSupport_normed
  have hint := ((hd.continuous_fderiv (by simp)).integrable_of_hasCompactSupport
    (μ := volume) (hs.fderiv ℝ)).norm
  unfold raw
  rw [(hs.hasFDerivAt_convolution_left (lsmul ℝ ℝ) hd hi.locallyIntegrable x).fderiv,
    convolution_def]
  apply norm_integral_le_of_norm_le hint
  refine Eventually.of_forall fun y => ?_
  change ‖((lsmul ℝ ℝ).precompL (X d) (fderiv ℝ (kernel d) y)) (chi S (x-y))‖ ≤ _
  by_cases h : x-y ∈ S
  · have he : ((lsmul ℝ ℝ).precompL (X d) (fderiv ℝ (kernel d) y)) (chi S (x-y)) =
        fderiv ℝ (kernel d) y := by
      ext v
      change (fderiv ℝ (kernel d) y) v * chi S (x-y) = _
      simp [chi, h]
    exact (congrArg norm he).le
  · simp [chi, h]

theorem smooth_lip (ho : IsOpen S) (hb : Bornology.IsBounded S) (hp : 0 < b)
    (x y : X d) : |smooth S b x - smooth S b y| * b ≤ slope d * dist x y := by
  let T := (fun z => b • z) ⁻¹' S
  have hi := scaled_int ho hb hp
  have h : ContDiff ℝ 1 (raw T) := (bump d).hasCompactSupport_normed.contDiff_convolution_left
    (lsmul ℝ ℝ) (bump d).contDiff_normed hi.locallyIntegrable
  have hl : LipschitzWith ⟨slope d, slope_nn d⟩ (raw T) :=
    lipschitzWith_of_nnNorm_fderiv_le (h.differentiable (by simp)) (fun z => raw_deriv hi z)
  have hx := hl.dist_le_mul (b⁻¹ • x) (b⁻¹ • y)
  rw [Real.dist_eq, dist_smul₀, Real.norm_of_nonneg (inv_nonneg.mpr hp.le)] at hx
  change _ ≤ slope d * (b⁻¹ * dist x y) at hx
  exact (mul_le_mul_of_nonneg_right hx hp.le).trans_eq (by field_simp)

theorem smooth_eq (S : Set (X d)) (hp : 0 < b) (x : X d) :
    smooth S b x = ∫ z, kernel d z * chi S (x - b • z) := by
  unfold smooth raw
  rw [convolution_def]
  apply integral_congr_ae
  refine Eventually.of_forall fun z => ?_
  change kernel d z * chi ((fun z => b • z) ⁻¹' S) (b⁻¹ • x - z) = kernel d z * chi S (x - b • z)
  have hm : b⁻¹ • x - z ∈ (fun z => b • z) ⁻¹' S ↔ x - b • z ∈ S := by
    change b • (b⁻¹ • x - z) ∈ S ↔ _
    rw [smul_sub, smul_inv_smul₀ hp.ne']
  by_cases hx : x - b • z ∈ S
  · rw [chi, indicator_of_mem (hm.mpr hx), chi, indicator_of_mem hx]
  · rw [chi, indicator_of_notMem (mt hm.mp hx), chi, indicator_of_notMem hx]

theorem smooth_int (ho : IsOpen S) (b : ℝ) (x : X d) :
    Integrable (fun z => kernel d z * chi S (x - b • z)) := by
  have hm : Measurable (chi S) := measurable_const.indicator ho.measurableSet
  have hc : Continuous (fun z : X d => x - b • z) := by fun_prop
  refine (kernel_int d).mono' ((kernel_int d).aestronglyMeasurable.mul
    (hm.comp hc.measurable).aestronglyMeasurable) ?_
  refine Eventually.of_forall fun z => ?_
  by_cases h : x - b • z ∈ S <;> simp [chi, h, Real.norm_of_nonneg (kernel_nn z), kernel_nn z]

theorem smooth_mem (ho : IsOpen S) (hp : 0 < b) (x : X d) : smooth S b x ∈ Icc (0 : ℝ) 1 := by
  rw [smooth_eq S hp x]
  refine ⟨integral_nonneg (fun z => mul_nonneg (kernel_nn z) (indicator_nonneg
    (fun _ _ => zero_le_one) _)), ?_⟩
  refine (integral_mono (smooth_int ho b x) (kernel_int d) (fun z => ?_)).trans_eq (kernel_one d)
  by_cases h : x - b • z ∈ S <;> simp [chi, h, kernel_nn z]

theorem smooth_const (S : Set (X d)) (hp : 0 < b) {x : X d} {c : ℝ}
    (hc : ∀ y ∈ ball x (b/8), chi S y = c) : smooth S b x = c := by
  rw [smooth_eq S hp x, ← one_mul c, ← kernel_one d, ← integral_mul_const]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  by_cases hz : kernel d z = 0
  · simp [hz]
  have h : x - b • z ∈ ball x (b/8) := by
    rw [mem_ball, dist_eq_norm, sub_right_comm, sub_self, zero_sub, norm_neg, norm_smul,
      Real.norm_of_nonneg hp.le]
    nlinarith [kernel_support hz]
  exact congrArg (kernel d z * ·) (hc _ h)

theorem smooth_support (S : Set (X d)) (hp : 0 < b) :
    Function.support (smooth S b) ⊆ thickening (b/8) S := by
  intro x hx
  by_contra h
  apply hx
  refine smooth_const _ hp fun y hy => indicator_of_notMem ?_ _
  exact fun hm => h (mem_thickening_iff.mpr ⟨y, hm, (dist_comm x y).trans_lt hy⟩)

theorem smooth_compact (hb : Bornology.IsBounded S) (hp : 0 < b) :
    HasCompactSupport (smooth S b) :=
  HasCompactSupport.of_support_subset_isCompact
    (hb.thickening (δ := b/8)).isCompact_closure ((smooth_support S hp).trans subset_closure)

end Packing.Exterior
