-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Packing.Core
public import Packing.GramFactor

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
namespace Packing.PhaseCosts
open Classical Stability GramFactor
variable {d : ℕ} {R τ M l : ℝ} {κ : Cutoffs} {f U : X d → ℝ}

/-- Integrating the fundamental theorem of calculus over all translates. -/
theorem kernel_translation (κ : Cutoffs) {h : ℝ} (hh : 0 < h) :
    (∫ t, |κ.K (t+h) - κ.K t|) ≤ h * variation κ := by
  let μ := volume.restrict (Ioc 0 h)
  let D := fun (s t : ℝ) => |deriv κ.K (t+s)|
  have hc : Continuous (deriv κ.K) := (SchwartzMap.derivCLM ℝ ℝ κ.K).continuous
  have hi : Integrable (fun t => |deriv κ.K t|) :=
    (SchwartzMap.derivCLM ℝ ℝ κ.K).integrable.abs
  have he (s : ℝ) : (∫ t, D s t) = variation κ :=
    integral_add_right_eq_self (fun t => |deriv κ.K t|) s
  have hI : Integrable (Function.uncurry D) (μ.prod volume) := by
    have hd : Continuous (Function.uncurry D) := by unfold Function.uncurry D; fun_prop
    refine (integrable_prod_iff hd.aestronglyMeasurable).mpr
      ⟨Eventually.of_forall (fun s => hi.comp_add_right s),?_⟩
    have hnorm (s t) : ‖Function.uncurry D (s,t)‖ = D s t := by simp [D]
    simp_rw [hnorm,he]
    exact integrable_const _
  have hnorm (t : ℝ) : |κ.K (t+h) - κ.K t| ≤ ∫ s, D s t ∂μ := by
    have he' := intervalIntegral.integral_deriv_eq_sub (a := t) (b := t+h)
      (fun x _ => κ.K.differentiable x) (hc.intervalIntegrable _ _)
    have eq := intervalIntegral.integral_comp_add_left (a := 0) (b := h) (deriv κ.K) t
    rw [add_zero] at eq
    rw [← he',← eq,intervalIntegral.integral_of_le hh.le]
    simpa only [Real.norm_eq_abs] using
      (norm_integral_le_integral_norm (μ := μ) (fun s => deriv κ.K (t+s)))
  refine (integral_mono ((κ.K.integrable.comp_add_right h).sub κ.K.integrable).abs
    hI.integral_prod_right hnorm).trans_eq ?_
  change (∫ t, ∫ s, D s t ∂μ) = _
  rw [← integral_integral_swap hI]
  simp_rw [he]
  simp [μ,Real.volume_real_Ioc,hh.le]

def slide (R h : ℝ) (x : X d) := wrap R (x - axial d (-h))

theorem wrap_slide (hr : 0 < R) (x : X d) (h t : ℝ) :
    wrap R (slide R h x - axial d (t+h)) = wrap R (x - axial d t) := by
  ext i
  have he (a b : ℝ) : Int.fract ((R * Int.fract (a/R) - b) / R) =
      Int.fract ((a-b)/R) := by
    rw [sub_div,mul_div_cancel_left₀ _ hr.ne',Int.fract_fract_sub,sub_div]
  simp only [wrap,slide,WithLp.ofLp_toLp,PiLp.sub_apply,he,axial]
  split <;> ring_nf

theorem smooth_slide (κ : Cutoffs) (hr : 0 < R) (x : X d) (h : ℝ) :
    smoothField κ R f (slide R h x) =
      ∫ t, κ.K (t+h) * f (wrap R (x - axial d t)) := by
  unfold smoothField
  rw [← integral_add_right_eq_self (fun y =>
    κ.K y * f (wrap R (slide R h x - axial d y))) h]
  simp_rw [wrap_slide hr]

theorem joint_kernel {a : ℝ → ℝ} (hr : 0 < R) (hf : Potential (cube d R) f 1)
    (ha : Integrable a) :
    Integrable (Function.uncurry fun (x : X d) (t : ℝ) =>
      a t * f (wrap R (x - axial d t))) ((volume.restrict (cube d R)).prod volume) := by
  let _ := finite_cell d R
  have hj := wrap_joint d hr
  let μ := volume.restrict (cube d R)
  refine (ha.abs.comp_snd μ).mono' ?_ ?_
  · exact (ha.comp_snd μ).aestronglyMeasurable.mul (hf.1.comp_quasiMeasurePreserving hj)
  filter_upwards [hj.ae hf.2] with z hz
  change ‖a z.2 * f (wrap R (z.1 - axial d z.2))‖ ≤ |a z.2|
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hz.1]
  exact mul_le_of_le_one_right (abs_nonneg _) hz.2

/-- The whole-cell L¹ change of the smoothed field pays for every adjacent
step difference at once. The estimate is independent of the axial mesh. -/
theorem smooth_translation (κ : Cutoffs) (hr : 0 < R) (hf : Potential (cube d R) f 1)
    {h : ℝ} (hh : 0 < h) :
    Stability.average R (fun x => |smoothField κ R f (slide R h x) - smoothField κ R f x|) ≤
      h * variation κ * Stability.average R f := by
  let _ := finite_cell d R
  let μ := volume.restrict (cube d R)
  let a := fun t => |κ.K (t+h) - κ.K t|
  let F := fun (x : X d) (t : ℝ) => a t * f (wrap R (x - axial d t))
  have ha : Integrable a := ((κ.K.integrable.comp_add_right h).sub κ.K.integrable).abs
  have hi := joint_kernel hr hf ha
  have hj := joint_kernel hr hf (κ.K.integrable.comp_add_right h)
  have hk := joint_kernel hr hf κ.K.integrable
  have he (t : ℝ) : (∫ x, F x t ∂μ) = a t * ∫ x, f x ∂μ := by
    unfold F μ
    rw [integral_const_mul,integral_wrap hr (axial d t) hf.1]
  have h0 : (∫ x, |smoothField κ R f (slide R h x) - smoothField κ R f x| ∂μ) ≤
      ∫ x, ∫ t, F x t ∂volume ∂μ := by
    refine integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
      hi.integral_prod_left ?_
    filter_upwards [hj.prod_right_ae,hk.prod_right_ae,hi.prod_right_ae,
      Measure.ae_ae_of_ae_prod ((wrap_joint d hr).ae hf.2)] with x h1 h2 h3 h4
    change |smoothField κ R f (slide R h x) - smoothField κ R f x| ≤ _
    simp only [Function.uncurry] at h1 h2
    rw [smooth_slide κ hr,smoothField,← integral_sub h1 h2,← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae ?_)
    filter_upwards [h4] with t ht
    change ‖κ.K (t+h) * f (wrap R (x - axial d t)) -
      κ.K t * f (wrap R (x - axial d t))‖ = F x t
    rw [← sub_mul,Real.norm_eq_abs,abs_mul,abs_of_nonneg ht.1]
  rw [integral_integral_swap hi] at h0
  change _ ≤ ∫ t, ∫ x, F x t ∂μ at h0
  simp_rw [he] at h0
  rw [integral_mul_const] at h0
  unfold Stability.average
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (h0.trans
    (mul_le_mul_of_nonneg_right (kernel_translation κ hh) hf.nonneg)) (pow_nonneg hr.le _)

end Packing.PhaseCosts
