-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Packing.Core
public import Packing.PhaseCosts.Windows

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
namespace Packing.PhaseCosts
open Classical Stability GramFactor Stability.Fourier Stability.Diagonal
variable {d : ℕ} {R τ M l : ℝ} {κ : Cutoffs} {f U : X d → ℝ}

variable {h : ℝ} {n j : ℕ} {F : X (d+1) → ℝ}

variable {δ : ℝ} {φ : ℝ → X d → ℝ}

def Oscillation (R h δ : ℝ) (φ : ℝ → X d → ℝ) : Prop :=
  ∀ t ∈ Icc 0 R, ∀ s ∈ Icc 0 R, |t-s| ≤ h → ∀ y ∈ cube d R, |φ t y - φ s y| ≤ δ

def timed (R : ℝ) (F : X (d+1) → ℝ) (φ : ℝ → X d → ℝ) (t : ℝ) :=
  Stability.average R fun y => F (pack t y) * φ t y

def frozenAt (R h : ℝ) (F : X (d+1) → ℝ) (φ : ℝ → X d → ℝ) (j : ℕ) (t : ℝ) :=
  Stability.average R fun y => bin h j F y * φ t y

theorem mul_cont {a : ℝ × X d → ℝ} {I : Set ℝ} (hi : MeasurableSet I) (hb : I ⊆ Icc 0 R)
    (ha : Integrable a ((volume.restrict I).prod (cell d R)))
    (hc : Continuous (Function.uncurry φ)) :
    Integrable (fun z => a z * φ z.1 z.2) ((volume.restrict I).prod (cell d R)) := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := R) |>.prod
    (cube_bounded d R).isCompact_closure).exists_bound_of_continuousOn hc.continuousOn
  refine (ha.norm.mul_const C).mono' (ha.aestronglyMeasurable.mul hc.aestronglyMeasurable) ?_
  rw [cell, Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (hi.prod (cube_open d R).measurableSet)] with z hz
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hC z ⟨hb hz.1,subset_closure hz.2⟩) (norm_nonneg _)

theorem timed_int (hf : Potential (cube (d+1) R) F M)
    (hc : Continuous (Function.uncurry φ)) :
    Integrable (timed R F φ) (line R) := by
  let _ := finite_cell d R
  have ha := (pack_preserving d R).integrable_comp_of_integrable (pot_int hf)
  exact (mul_cont measurableSet_Ioo Ioo_subset_Icc_self ha hc).integral_prod_left.div_const _

theorem part_inc (hh : 0 < h) (hR : (n:ℝ)*h = R) (hj : j < n) :
    part h j ≤ line R := Measure.restrict_mono (part_sub hh hR hj) le_rfl

theorem frozen_int (hh : 0 < h) (hR : (n:ℝ)*h = R) (hj : j < n)
    (hf : Potential (cube (d+1) R) F M) (hc : Continuous (Function.uncurry φ)) :
    Integrable (frozenAt R h F φ j) (part h j) := by
  let _ := finite_cell d R
  let _ : IsFiniteMeasure (part h j) := by unfold part interval; infer_instance
  have ha := (pot_int (bin_bounds hh hR hj hf)).comp_snd (part h j)
  exact (mul_cont measurableSet_Ioo ((part_sub hh hR hj).trans Ioo_subset_Icc_self)
    ha hc).integral_prod_left.div_const _

/-- Against a test function of oscillation δ on a cell, replacing a nonnegative
density by its mean has an error at most twice δ times its mass. -/
theorem avg_test {a φ : ℝ → ℝ} (hh : 0 < h) (ha : Integrable a (part h j))
    (hp : ∀ᵐ t ∂part h j, 0 ≤ a t) (hc : Continuous φ)
    (ho : ∀ t ∈ interval h j, |φ t - φ (j*h)| ≤ δ) :
    |(∫ t, ((∫ s, a s ∂part h j) / h) * φ t ∂part h j) -
      ∫ t, a t * φ t ∂part h j| ≤ 2*δ * ∫ t, a t ∂part h j := by
  let μ := part h j
  let _ : IsFiniteMeasure μ := by unfold μ part interval; infer_instance
  let c := (∫ s, a s ∂μ) / h
  have h0 : 0 ≤ c := div_nonneg (integral_nonneg_of_ae hp) hh.le
  have hmean : (∫ _t, c ∂μ) = ∫ t, a t ∂μ := by
    simp only [μ,part,interval,setIntegral_const,Real.volume_real_Ioo,smul_eq_mul]
    rw [show ((j:ℝ)+1)*h - j*h = h by ring,max_eq_left hh.le]
    exact mul_div_cancel₀ _ hh.ne'
  have hbound (g : ℝ → ℝ) (hg : Integrable g μ) (hgp : ∀ᵐ t ∂μ, 0 ≤ g t) :
      |(∫ t, g t * φ t ∂μ) - (∫ t, g t ∂μ) * φ (j*h)| ≤ δ * ∫ t, g t ∂μ := by
    obtain ⟨C,hC⟩ := (isCompact_Icc (a := (j:ℝ)*h) (b := (j+1:ℝ)*h)).exists_bound_of_continuousOn
      hc.continuousOn
    have hgφ : Integrable (fun t => g t * φ t) μ := by
      refine (hg.norm.mul_const C).mono' (hg.aestronglyMeasurable.mul hc.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem (s := interval h j) measurableSet_Ioo] with t ht
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hC t (Ioo_subset_Icc_self ht)) (norm_nonneg _)
    rw [← integral_mul_const,← integral_sub hgφ (hg.mul_const _),← Real.norm_eq_abs,
      ← integral_const_mul]
    refine (norm_integral_le_integral_norm _).trans
      (integral_mono_ae (hgφ.sub (hg.mul_const _)).norm (hg.const_mul _) ?_)
    filter_upwards [hgp,ae_restrict_mem (s := interval h j) measurableSet_Ioo] with t ht ht'
    change ‖g t * φ t - g t * φ (j*h)‖ ≤ δ * g t
    rw [← mul_sub,Real.norm_eq_abs,abs_mul,abs_of_nonneg ht,mul_comm]
    exact mul_le_mul_of_nonneg_right (ho t ht') ht
  have h1 := hbound (fun _ => c) (integrable_const _) (Eventually.of_forall fun _ => h0)
  rw [hmean] at h1
  have h2 := hbound a ha hp
  change |(∫ t, c * φ t ∂μ) - ∫ t, a t * φ t ∂μ| ≤ 2*δ * ∫ t, a t ∂μ
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith only [h1.1,h1.2,h2.1,h2.2]

theorem part_error (hr : 0 < R) (hh : 0 < h) (hR : (n:ℝ)*h = R) (hj : j < n)
    (hf : Potential (cube (d+1) R) F M) (hc : Continuous (Function.uncurry φ))
    (ho : Oscillation R h δ φ) :
    |(∫ t, frozenAt R h F φ j t ∂part h j) - ∫ t, timed R F φ t ∂part h j| ≤
      2 * δ * (h * Stability.average R (bin h j F)) := by
  let _ := finite_cell d R
  let _ : IsFiniteMeasure (part h j) := by unfold part interval; infer_instance
  have hsub := (part_sub hh hR hj).trans Ioo_subset_Icc_self
  have ha := part_int hh hR hj hf
  have hfi := (pot_int (bin_bounds hh hR hj hf)).comp_snd (part h j)
  let a := fun (t : ℝ) (y : X d) => F (pack t y) * φ t y
  let b := fun (t : ℝ) (y : X d) => bin h j F y * φ t y
  have hA : Integrable (Function.uncurry a) ((part h j).prod (cell d R)) :=
    mul_cont measurableSet_Ioo hsub ha hc
  have hB : Integrable (Function.uncurry b) ((part h j).prod (cell d R)) :=
    mul_cont measurableSet_Ioo hsub hfi hc
  have he : (∫ y, ∫ t, F (pack t y) ∂part h j ∂cell d R) =
      h * (∫ y, bin h j F y ∂cell d R) := by
    unfold bin
    rw [integral_div,mul_div_cancel₀ _ hh.ne']
  have hm : ∀ᵐ y ∂cell d R, ∀ᵐ t ∂line R, F (pack t y) ∈ Icc 0 M :=
    Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae
      ((pack_preserving d R).quasiMeasurePreserving.ae hf.2))
  have hiA : Integrable (fun y => ∫ t, a t y ∂part h j) (cell d R) := hA.integral_prod_right
  have hiB : Integrable (fun y => ∫ t, b t y ∂part h j) (cell d R) := hB.integral_prod_right
  change |(∫ t, (∫ y, b t y ∂cell d R) / R^d ∂part h j) -
      ∫ t, (∫ y, a t y ∂cell d R) / R^d ∂part h j| ≤ _
  rw [integral_div,integral_div,← sub_div,abs_div,abs_of_pos (pow_pos hr d),Stability.average,
    ← mul_div_assoc,← mul_div_assoc,integral_integral_swap hB,integral_integral_swap hA,
    ← integral_sub hiB hiA]
  refine div_le_div_of_nonneg_right ?_ (pow_nonneg hr.le _)
  change _ ≤ 2 * δ * (h * (∫ y, bin h j F y ∂cell d R))
  rw [← he,← integral_const_mul,← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans (integral_mono_ae
    (hB.integral_prod_right.sub hA.integral_prod_right).norm
    (ha.integral_prod_right.const_mul _) ?_)
  filter_upwards [hm,ha.prod_left_ae,ae_restrict_mem (cube_open d R).measurableSet]
    with y hy hy' hy0
  have htest : Continuous (fun t => φ t y) := hc.comp (continuous_id.prodMk continuous_const)
  change ‖(∫ t, b t y ∂part h j) - ∫ t, a t y ∂part h j‖ ≤ _
  rw [Real.norm_eq_abs]
  refine avg_test (a := fun t => F (pack t y)) (j := j) (φ := fun t => φ t y) hh hy'
    ((hy.filter_mono (ae_mono (part_inc hh hR hj))).mono fun _ hy => hy.1) htest ?_
  intro t ht
  have hs : j*h ∈ Icc (0:ℝ) R := ⟨by positivity,ht.1.le.trans (hsub ht).2⟩
  exact ho t (hsub ht) _ hs (abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩) y hy0

theorem grid_error (hr : 0 < R) (hh : 0 < h) (hR : (n:ℝ)*h = R)
    (hf : Potential (cube (d+1) R) F M) (hc : Continuous (Function.uncurry φ))
    (ho : Oscillation R h δ φ) :
    |(∑ j ∈ Finset.range n, ∫ t, frozenAt R h F φ j t ∂part h j) -
      ∫ t, timed R F φ t ∂line R| ≤ 2 * δ * (R * Stability.average R F) := by
  rw [← sum_parts hh hR (timed_int hf hc),← Finset.sum_sub_distrib,
    ← bin_mass hr hh hR hf,Finset.mul_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj =>
    part_error hr hh hR (Finset.mem_range.mp hj) hf hc ho)

end Packing.PhaseCosts
