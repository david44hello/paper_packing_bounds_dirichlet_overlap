-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Packing.Directional
public import Packing.Geometry.Cost
public import Packing.ChordScale
public import Packing.Foundations
public import Packing.Configurations
public import Packing.HeatComparison

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology Bornology
namespace Packing
namespace Lines
open Packing.Geometry
variable {d : ℕ} {U : Set (X d)} {e x : X d} {u : X d → ℝ}

private theorem density_meas (ho : IsOpen U) (hu : u ∈ HeatDomain.testFunctions U) :
    Measurable (Geometry.density U u) := by
  have hc : Continuous (fun x => (1-u x)^2) := (continuous_const.sub hu.1.continuous).pow 2
  refine (hc.measurable.indicator ho.measurableSet).add ?_
  rw [show Geometry.grad u = fun x => ‖fderiv ℝ u x‖^2 from funext fun x => (Geometry.norm_grad x).symm]
  exact ((hu.1.continuous_fderiv (by simp)).norm.pow 2).measurable

private theorem line_cost (ho : IsOpen U) (hb : IsBounded U) (he : ‖e‖ = 1)
    (hu : u ∈ HeatDomain.testFunctions U) (hx : x ∈ U) :
    chordLength U e x ≤ (1+chordLength U e x) *
      ∫ t in fiber U e x, Geometry.density U u (x+t • e) := by
  let a := left U e x
  let b := right U e x
  let v (t : ℝ) := x + t • e
  let C (t : ℝ) := (1-u (v t))^2 + ‖fderiv ℝ u (v t)‖^2
  have heq (t) (ht : t ∈ fiber U e x) : Geometry.density U u (v t) = C t := by
    rw [Geometry.density,Geometry.err,indicator_of_mem (mem ht),← Geometry.norm_grad]
  have hc : Continuous C := by
    have hv : Continuous v := by unfold v; fun_prop
    exact ((continuous_const.sub (hu.1.continuous.comp hv)).pow 2).add
      ((((hu.1.continuous_fderiv (by simp)).comp hv).norm).pow 2)
  have hn := endpoints ho hb he hx
  have hab : a < b := hn.1.trans hn.2
  have h0 : clipped u (v b) = 0 := (off hu (end_not_mem ho hb he hx)).eq_of_nhds
  let w (t : ℝ) := clipped u (v t)
  have hw : ContDiff ℝ 1 w := along_diff (clipped_diff hu) e x
  have hp := linear_parts hab w hw h0
  have hd : Continuous (fun t => (t-a)*deriv w t) :=
    (continuous_id.sub continuous_const).mul (hw.continuous_deriv (by simp))
  have hf : fiber U e x = Ioo a b := fiber_eq ho hb he x
  rw [show (∫ t in fiber U e x, Geometry.density U u (x+t • e)) =
      ∫ t in fiber U e x, C t from setIntegral_congr_fun
        (fiber_open ho e x).measurableSet heq, hf,length_eq ho hb he hx,← integral_const_mul]
  change b-a ≤ ∫ t in Ioo a b, (1+(b-a))*C t
  have hi' := (hc.const_mul (1+(b-a)))
  have hci : IntegrableOn (fun _ : ℝ => (1:ℝ)) (Ioo a b) :=
    integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  have hw' : IntegrableOn w (Ioo a b) := hw.continuous.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hd' : IntegrableOn (fun t => (t-a)*deriv w t) (Ioo a b) :=
    hd.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hh : (∫ t in Ioo a b, (1-w t) - (t-a)*deriv w t) = b-a := by
    have hciw : IntegrableOn (fun x => 1-w x) (Ioo a b) := hci.sub hw'
    rw [integral_sub hciw hd',integral_sub hci hw',hp,setIntegral_const,
      Real.volume_real_Ioo_of_le hab.le,smul_eq_mul]
    ring
  refine hh.ge.trans (setIntegral_mono_on ((hci.sub hw').sub hd')
    (hi'.integrableOn_Icc.mono_set Ioo_subset_Icc_self) measurableSet_Ioo ?_)
  intro t ht
  have h := (fderiv ℝ (clipped u) (v t)).le_opNorm e
  rw [he,mul_one] at h
  have h' : |deriv w t| ≤ C t := by
    rw [show deriv w t = fderiv ℝ (clipped u) (v t) e from along_deriv (clipped_diff hu) e x t,
      ← Real.norm_eq_abs,← heq t (hf.symm ▸ ht)]
    exact h.trans (derivative_bound hu _)
  have ha : 1 - w t ≤ C t := by
    unfold w clipped C
    linarith [sq_nonneg ‖fderiv ℝ u (v t)‖]
  have hd0 := (abs_le.mp h').1
  have hC := (abs_nonneg _).trans h'
  have h₁ := mul_le_mul_of_nonneg_left hd0 (sub_nonneg.mpr ht.1.le)
  have h₂ := mul_le_mul_of_nonneg_right (sub_le_sub_right ht.2.le a) hC
  linarith only [ha,h₁,h₂]

private theorem integrated_cost (ho : IsOpen U) (hb : IsBounded U) (he : ‖e‖ = 1)
    (hu : u ∈ HeatDomain.testFunctions U) (q : ℝ) :
    vol U * (2*q-q^2) - chord U e * q^2 ≤ HeatDomain.cost U 1 u := by
  let g := fun y => (2*q-q^2) - chordLength U e y * q^2
  have hg : IntegrableOn g U := (integrableOn_const hb.measure_lt_top.ne).sub
    ((integrableOn_chordLength ho hb he).mul_const (q^2))
  have hm : Measurable g := measurable_const.sub
    ((measurable_chordLength ho hb he).mul_const (q^2))
  have hD := density_integrable ho hb hu
  have hg' : (∫ y in U, g y) = vol U * (2*q-q^2) - chord U e * q^2 := by
    unfold g
    rw [integral_sub (integrableOn_const hb.measure_lt_top.ne)
      ((integrableOn_chordLength ho hb he).mul_const (q^2)),setIntegral_const,
      smul_eq_mul,integral_mul_const]
    rfl
  rw [← hg',Geometry.cost_eq ho hb hu]
  refine le_trans ?_ (setIntegral_le_integral (s := U) hD
    (Eventually.of_forall (density_nonneg U u)))
  rw [← sub_nonneg,← integral_sub hD.integrableOn hg,
    chord_average (f := fun x => Geometry.density U u x - g x) ho hb he ((density_meas ho hu).sub hm) (hD.integrableOn.sub hg)]
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem ho.measurableSet] with y hy
  have hl := length_pos ho hb he hy
  apply smul_nonneg (inv_nonneg.mpr hl.le)
  have hgd : IntegrableOn (fun t : ℝ => Geometry.density U u (y+t • e)) (fiber U e y) := by
    let v := fun t : ℝ => y + t • e
    have hv : Continuous v := by unfold v; fun_prop
    have hc : Continuous (fun t => (1-u (v t))^2 + ‖fderiv ℝ u (v t)‖^2) :=
      ((continuous_const.sub (hu.1.continuous.comp hv)).pow 2).add
        (((hu.1.continuous_fderiv (by simp)).comp hv).norm.pow 2)
    have hic := hc.integrableOn_Icc (a := left U e y) (b := right U e y) (μ := volume)
    have hf := hic.mono_set Ioo_subset_Icc_self
    rw [← fiber_eq ho hb he] at hf
    refine hf.congr_fun ?_ (fiber_open ho e y).measurableSet
    intro t ht
    simp only [Geometry.density,Geometry.err,indicator_of_mem (mem ht),← Geometry.norm_grad,v]
  have hgg (t) (ht : t ∈ fiber U e y) : g (y+t • e) = g y := by
    unfold g
    rw [length_along ho hb he ht]
  have hfi : volume (fiber U e y) ≠ ⊤ := by
    rw [fiber_eq ho hb he, Real.volume_Ioo]
    exact ENNReal.ofReal_ne_top
  have heq : (∫ t in fiber U e y, Geometry.density U u (y+t • e) - g (y+t • e)) =
      (∫ t in fiber U e y, Geometry.density U u (y+t • e)) - chordLength U e y * g y := by
    rw [← show volume.real (fiber U e y) = chordLength U e y from rfl,← smul_eq_mul,
      ← setIntegral_const,← integral_sub hgd (integrableOn_const hfi)]
    exact setIntegral_congr_fun (fiber_open ho e y).measurableSet fun t ht => by rw [hgg t ht]
  rw [heq,sub_nonneg]
  have haux : (1 + chordLength U e y) * g y ≤ 1 := by
    unfold g
    linarith only [sq_nonneg (1 - (1+chordLength U e y)*q)]
  apply le_of_mul_le_mul_left _ (show 0 < 1 + chordLength U e y by positivity)
  rw [mul_left_comm]
  exact (mul_le_of_le_one_right hl.le haux).trans (line_cost ho hb he hu hy)

/-- Heat-content loss controlled by one chord integral. -/
theorem loss_bound (ho : IsOpen U) (hb : IsBounded U) (hn : U.Nonempty) (he : ‖e‖ = 1) :
    1 / (1 + chord U e / vol U) ≤ loss U / vol U := by
  have hv := vol_pos ho hb hn
  have hc := chord_nonneg U e
  let q := vol U / (vol U + chord U e)
  rw [le_div_iff₀ hv]
  unfold loss HeatDomain.loss
  refine le_csInf ⟨_,0,(HeatDomain.testFunctions U).zero_mem,rfl⟩ ?_
  rintro _ ⟨u,hu,rfl⟩
  refine le_trans (le_of_eq ?_) (integrated_cost ho hb he hu q)
  unfold q
  have hh : 0 < vol U + chord U e := by positivity
  field_simp
  ring

open scoped Pointwise

/-- The lower bound on relative loss in any unit direction at frequency k. -/
theorem loss_chord (ho : IsOpen U) (hb : IsBounded U) (hn : U.Nonempty)
    (he : ‖e‖ = 1) {k : ℝ} (hk : 0 < k) :
    1 / (1 + chordArg U k e) ≤ loss (dilate k U) / vol (dilate k U) := by
  have h := loss_bound (U := dilate k U) (ho.smul₀ hk.ne') (hb.smul₀ k)
    (hn.image _) he
  have eq : chord (dilate k U) e / vol (dilate k U) = chordArg U k e := by
    rw [chord_dilate he hk,Boxes.vol_scale U hk,pow_succ,mul_assoc,
        mul_div_mul_left _ _ (pow_pos hk d).ne']
    rfl
  rwa [eq] at h

private theorem log_comparison {M z : ℝ} (hm : 0 ≤ M)
    (hz : 1 / (1+M) ≤ z) (hz1 : z ≤ 1) :
    1 / (16 * ((1+M) * Real.log (Real.exp 1 + M)^4)) ≤ z / Real.log (Real.exp 1 / z)^4 := by
  have hz0 : 0 < z := lt_of_lt_of_le (by positivity) hz
  have he := Real.add_one_le_exp 1
  have h₀ : 1 ≤ Real.log (Real.exp 1 / z) := by
    simpa using Real.log_le_log (Real.exp_pos 1) (le_div_self (Real.exp_pos 1).le hz0 hz1)
  have h₁ : 1 ≤ Real.log (Real.exp 1 + M) := by
    simpa using Real.log_le_log (Real.exp_pos 1) (le_add_of_nonneg_right hm)
  have h₂ : Real.log (Real.exp 1 / z) ≤ 2 * Real.log (Real.exp 1 + M) := by
    have hz' : 1 / z ≤ 1+M := (div_le_iff₀ hz0).mpr (by
      rw [mul_comm]
      exact (div_le_iff₀ (by positivity : 0 < 1+M)).mp hz)
    have hl := Real.log_le_log (by positivity : 0 < 1/z)
      (hz'.trans (by linarith : 1+M ≤ Real.exp 1 + M))
    rw [Real.log_div (Real.exp_pos 1).ne' hz0.ne', Real.log_exp]
    rw [one_div,Real.log_inv] at hl
    linarith
  have hp : 0 < Real.log (Real.exp 1 / z) := by linarith
  calc
    _ = (1 / (1+M)) / (2 * Real.log (Real.exp 1 + M))^4 := by
      rw [div_div, mul_pow]
      ring
    _ ≤ _ := div_le_div₀ hz0.le hz (by positivity) (pow_le_pow_left₀ hp.le h₂ 4)

/-- The improvement before the overlap penalty in dimension at least three. -/
theorem heat_from_chord (hd : 3 ≤ d) (ho : IsOpen U) (hb : IsBounded U) (hn : U.Nonempty)
    (he : ‖e‖ = 1) {k ρ : ℝ} (hk : 0 < k) (hr : 0 ≤ ρ) :
    let M := chordArg U k e
    1 / (16 * ((1+M) * Real.log (Real.exp 1 + M)^4)) ≤ heatGain d (relativeLoss U k ρ) := by
  have hv := vol_pos ho hb hn
  have hm : 0 ≤ chordArg U k e := div_nonneg (mul_nonneg hk.le (chord_nonneg _ _)) hv.le
  have hz1 := (Retained.Z_unit ho hb hn hk hr).2
  simp only [heatGain,ite_eq_right (show d ≠ 2 by omega)]
  refine log_comparison hm ((loss_chord ho hb hn he hk).trans ?_) hz1
  let A := loss (dilate k U) / vol (dilate k U)
  have hu : A ≤ 1 := by
    exact (div_le_one (by rw [Boxes.vol_scale U hk]; positivity)).mpr (Stability.loss_le_volume _)
  unfold relativeLoss
  rcases le_total ρ 1 with h|h
  · rw [min_eq_right h,max_eq_left (sub_nonneg.mpr h)]
    unfold A at hu
    linarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hu)]
  · rw [min_eq_left h,max_eq_right (sub_nonpos.mpr h),zero_add,one_mul]

end Lines
end Packing
