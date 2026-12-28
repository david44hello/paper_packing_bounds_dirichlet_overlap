-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Section 3. Wrapped translations and smoothing on the open cell.
module
public import Packing.Core
public import Packing.Cubes
public import Packing.Stability.Torus

@[expose] public noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace Packing.GramFactor
open Classical Stability
variable {d : ℕ} {R : ℝ} {f : X d → ℝ}

theorem finite_cell (d : ℕ) (R : ℝ) : IsFiniteMeasure (volume.restrict (cube d R)) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact (cube_bounded d R).measure_lt_top⟩

/-- The representative at an endpoint does not affect the pushforward measure. -/
theorem wrap_line (hr : 0 < R) (b : ℝ) :
    MeasurePreserving (fun x : ℝ => R * Int.fract ((x - b) / R))
      (volume.restrict (Ioo 0 R)) (volume.restrict (Ioo 0 R)) := by
  let w := fun x : ℝ => R * Int.fract (x / R)
  have hw : Measurable (fun x : ℝ => w (x - b)) :=
    measurable_const.mul (((measurable_id.sub measurable_const).div_const R).fract)
  refine ⟨hw, Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply hw hs, ← measureReal_eq_measureReal_iff]
  rw [← integral_indicator_one (hw hs), ← integral_indicator_one hs]
  let g := fun x : ℝ => s.indicator (fun _ => (1 : ℝ)) (w x)
  have hp : Function.Periodic g R := by
    intro x
    simp only [g,w,add_div,div_self hr.ne',Int.fract_add_one]
  have eq : (∫ x in Ioo 0 R, g (x - b)) = ∫ x in Ioo 0 R, g x := by
    rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hr.le, ← intervalIntegral.integral_of_le hr.le,
      intervalIntegral.integral_comp_sub_right]
    simpa only [zero_add,zero_sub,sub_eq_add_neg,add_comm R] using hp.intervalIntegral_add_eq (-b) 0
  refine Eq.trans ?_ (eq.trans ?_)
  · apply setIntegral_congr_fun measurableSet_Ioo
    intro x _
    simp only [g,indicator,mem_preimage,Pi.one_apply]
  · apply setIntegral_congr_fun measurableSet_Ioo
    intro x hx
    have he : w x = x := by
      rw [show w x = R * Int.fract (x / R) from rfl,
        Int.fract_eq_self.mpr ⟨div_nonneg hx.1.le hr.le,(div_lt_one hr).mpr hx.2⟩,
        mul_div_cancel₀ _ hr.ne']
    simp only [g,he,indicator,Pi.one_apply]

/-- Arbitrary wrapped translations preserve Lebesgue measure restricted to the cube. -/
theorem wrap_preserving (hr : 0 < R) (b : X d) :
    MeasurePreserving (fun x => wrap R (x - b))
      (volume.restrict (cube d R)) (volume.restrict (cube d R)) := by
  let C : Set (Fin d → ℝ) := univ.pi fun _ => Ioo 0 R
  have hm : MeasurableSet C := MeasurableSet.univ_pi fun _ => measurableSet_Ioo
  have he : cube d R = WithLp.ofLp ⁻¹' C := by ext x; simp [cube,C,Set.pi]
  have he' : WithLp.toLp 2 ⁻¹' cube d R = C := by ext x; simp [cube,C,Set.pi]
  have ha := (PiLp.volume_preserving_ofLp (Fin d)).restrict_preimage hm
  have hc := (PiLp.volume_preserving_toLp (Fin d)).restrict_preimage (cube_open d R).measurableSet
  rw [← he] at ha
  rw [he'] at hc
  have hb := measurePreserving_pi (fun _ : Fin d => volume.restrict (Ioo 0 R))
    (fun _ => volume.restrict (Ioo 0 R)) (fun i => wrap_line hr (b i))
  rw [← Measure.restrict_pi_pi] at hb
  exact hc.comp (hb.comp ha)

theorem integral_wrap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hr : 0 < R) (b : X d) {g : X d → E}
    (hg : AEStronglyMeasurable g (volume.restrict (cube d R))) :
    (∫ x in cube d R, g (wrap R (x - b))) = ∫ x in cube d R, g x := by
  have h := wrap_preserving hr b
  exact (integral_map h.measurable.aemeasurable (h.map_eq.symm ▸ hg)).symm.trans
    (congrArg (fun μ => ∫ x, g x ∂μ) h.map_eq)

/-- This joint non-singularity lets us smooth an a.e.-defined field directly.
The preimage of any null set on the cube has null horizontal sections. -/
theorem wrap_joint (d : ℕ) (hr : 0 < R) :
    QuasiMeasurePreserving (fun z : X d × ℝ => wrap R (z.1 - axial d z.2))
      ((volume.restrict (cube d R)).prod volume) (volume.restrict (cube d R)) := by
  let _ := finite_cell d R
  have hm : Measurable (fun z : X d × ℝ => wrap R (z.1 - axial d z.2)) := by
    refine (PiLp.volume_preserving_toLp (Fin d)).measurable.comp (measurable_pi_iff.mpr ?_)
    intro i
    change Measurable (fun z : X d × ℝ =>
      R * Int.fract ((z.1 i - (if i.val = 0 then z.2 else 0)) / R))
    split_ifs <;> fun_prop
  refine ⟨hm.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_⟩
  rw [Measure.map_apply hm hs, Measure.prod_apply_symm (hm hs)]
  refine lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun y => ?_)
  exact ((wrap_preserving hr (axial d y)).measure_preimage hs.nullMeasurableSet).trans h0

/-- Convolution with the axial probability kernel preserves the bounds and the mean. -/
theorem smoothing (κ : Cutoffs) (hr : 0 < R) (hf : Potential (cube d R) f 1) :
    Potential (cube d R) (smoothField κ R f) 1 ∧
      average R (smoothField κ R f) = average R f := by
  let _ := finite_cell d R
  let μ := volume.restrict (cube d R)
  let F := fun (x : X d) (y : ℝ) => κ.K y * f (wrap R (x - axial d y))
  have hj := wrap_joint d hr
  have hk : Integrable κ.K := κ.K.integrable
  have hi : Integrable (Function.uncurry F) (μ.prod volume) := by
    refine (hk.comp_snd μ).mono' ?_ ?_
    · exact (hk.comp_snd μ).aestronglyMeasurable.mul (hf.1.comp_quasiMeasurePreserving hj)
    · filter_upwards [hj.ae hf.2] with z hz
      change ‖κ.K z.2 * f (wrap R (z.1 - axial d z.2))‖ ≤ κ.K z.2
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (κ.positive _) hz.1)]
      exact mul_le_of_le_one_right (κ.positive _) hz.2
  constructor
  · refine ⟨hi.integral_prod_left.aestronglyMeasurable,?_⟩
    filter_upwards [hi.prod_right_ae,Measure.ae_ae_of_ae_prod (hj.ae hf.2)] with x hx hx'
    constructor
    · exact integral_nonneg_of_ae (hx'.mono fun y hy => mul_nonneg (κ.positive _) hy.1)
    · refine (integral_mono_ae hx hk ?_).trans_eq κ.probability
      exact hx'.mono fun y hy => mul_le_of_le_one_right (κ.positive _) hy.2
  · unfold Stability.average
    change (∫ x, ∫ y, F x y ∂volume ∂μ) / R^d = _
    rw [integral_integral_swap hi]
    have he (y : ℝ) : (∫ x, F x y ∂μ) = κ.K y * ∫ x, f x ∂μ := by
      unfold F μ
      rw [integral_const_mul,integral_wrap hr (axial d y) hf.1]
    simp_rw [he]
    rw [integral_mul_const,κ.probability,one_mul]

end Packing.GramFactor
