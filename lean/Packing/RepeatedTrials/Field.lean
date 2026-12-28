-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Repeated Fourier trials for the cube estimate in section 3.
module
public import Packing.Core
public import Packing.RepeatedTrials.Resolvent
public import Packing.GramFactor.Cell
import TauCeti.MeasureTheory.Function.Lp.Norm

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ComplexConjugate InnerProductSpace
namespace Packing.RepeatedTrials
open Classical Stability
variable {d n k r : ℕ} {R b A δ M : ℝ}

open HeatDomain (testFunctions)
variable {G : Set (X d)} {Z : ℝ}

/-- A scalar field and flux on the full torus, tested only in the repeated
open set G. No boundary identity on the torus is assumed. -/
structure Field (G : Set (X d)) (R Z : ℝ) where
  f : X d → ℝ
  H : X d → Shell.Trial d
  hf : Potential (cube d R) f 1
  hH : MemLp H 2
  supH : Function.support H ⊆ cube d R
  mean : average R f = Z
  energy : (∫ x in cube d R, f x ^ 2) + (∫ x, ‖H x‖ ^ 2) ≤ R ^ d * Z
  weak : ∀ u : testFunctions G, -(∫ x, ⟪Shell.realGrad u x,H x⟫_ℂ) =
    ((∫ x in G, f x * u.val x : ℝ) : ℂ)

theorem bounded_mem {f : X d → ℝ} (hf : Potential (cube d R) f 1) :
    MemLp f 2 (volume.restrict (cube d R)) := by
  let _ := GramFactor.finite_cell d R
  refine MemLp.of_bound hf.1 1 ?_
  filter_upwards [hf.2] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg hx.1]
  exact hx.2

theorem field_of_resolvent (h : HeatDomain.RegularData G) (hR : 0 < R)
    (hsub : G ⊆ cube d R) : Nonempty (Field G R (z G (cube d R))) := by
  obtain ⟨v,g,hv,hm,he,hw⟩ := resolvent h
  let Q := cube d R
  have ho := h.isOpen.measurableSet
  let f := fun x => 1 - G.indicator v x
  let H := G.indicator (fun x => -g x)
  have hf : Potential Q f 1 := by
    have hms : AEStronglyMeasurable (G.indicator v) volume :=
      (aestronglyMeasurable_indicator_iff ho).mpr hv.1
    refine ⟨aestronglyMeasurable_const.sub hms.restrict, ?_⟩
    apply ae_restrict_of_ae
    filter_upwards [(ae_restrict_iff' ho).mp hv.2] with x hx
    by_cases h : x ∈ G
    · rw [show f x = 1 - v x by simp [f,h]]
      exact ⟨sub_nonneg.mpr (hx h).2, sub_le_self _ (hx h).1⟩
    · simp [f,h]
  have hH : MemLp H 2 :=
    (memLp_indicator_iff_restrict ho.nullMeasurableSet).mpr (Lp.memLp g).neg
  have hG : (∫ x, ‖H x‖^2) = ‖g‖^2 := by
    rw [integral_norm_sq_eq_toReal_eLpNorm_sq hH.aestronglyMeasurable]
    unfold H
    rw [eLpNorm_indicator_eq_eLpNorm_restrict ho.nullMeasurableSet]
    change (eLpNorm (-(g : X d → Shell.Trial d)) 2 (volume.restrict G)).toReal ^ 2 = _
    rw [eLpNorm_neg, ← Lp.norm_def]
  have hpart (a : ℝ → ℝ) (ha : IntegrableOn (fun x => a (f x)) Q) :
      (∫ x in Q, a (f x)) = (∫ x in G, a (1-v x)) + vol (Q \ G) * a 1 := by
    rw [← integral_inter_add_sdiff ho ha,inter_eq_self_of_subset_right hsub]
    congr 1
    · exact setIntegral_congr_fun ho fun x hx => by simp [f,hx]
    · have he : (∫ x in Q \ G, a (f x)) = ∫ _x in Q \ G, a 1 :=
        setIntegral_congr_fun ((cube_open d R).measurableSet.diff ho)
          fun x hx => by simp [f,hx.2]
      rw [he,setIntegral_const,smul_eq_mul]
      rfl
  refine ⟨⟨f,H,hf,hH,support_indicator_subset.trans hsub,?_,?_,fun u => ?_⟩⟩
  · let _ := GramFactor.finite_cell d R
    let _ : IsFiniteMeasure (volume.restrict G) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact h.bounded.measure_lt_top⟩
    have hi : IntegrableOn v G := (MemLp.of_bound (p := 1) hv.1 1 (by
      filter_upwards [hv.2] with x hx
      rw [Real.norm_eq_abs,abs_of_nonneg hx.1]
      exact hx.2)).integrable le_rfl
    have he' := hpart id ((bounded_mem hf).integrable (by norm_num))
    simp only [id_eq,mul_one] at he'
    rw [integral_sub (integrable_const _) hi,setIntegral_const,smul_eq_mul,mul_one,hm] at he'
    unfold Stability.average z
    rw [cube_vol _ hR,he']
    change (vol G - (vol G - loss G) + vol (Q \ G)) / R^d = _
    unfold Q
    ring
  · have he' := hpart (fun t => t^2) (bounded_mem hf).integrable_sq
    rw [one_pow,mul_one] at he'
    rw [hG, he', z, cube_vol _ hR,mul_div_cancel₀ _ (pow_pos hR d).ne']
    unfold Q
    linarith only [he]
  · have hh : (∫ x, ⟪Shell.realGrad u x,H x⟫_ℂ) = -⟪Shell.gradMap G G u,g⟫_ℂ := by
      rw [L2.inner_def, ← integral_neg, ← integral_indicator ho]
      apply integral_congr_ae
      filter_upwards [(ae_restrict_iff' ho).mp (Shell.grad_ae G u)] with x hx
      by_cases hg : x ∈ G
      · simp [H,hg,hx hg]
      · simp [H,hg]
    rw [hh,neg_neg,hw]
    exact congrArg Complex.ofReal (setIntegral_congr_fun ho fun x hx => by simp [f,hx])

/-- Reducing both f and H by the same constant preserves the local equation
and costs less energy than the linear reduction in mass. -/
theorem Field.reduce (v : Field G R Z) {z₀ : ℝ} (hz : 0 ≤ z₀) (hle : z₀ ≤ Z) :
    Nonempty (Field G R z₀) := by
  let c := z₀ / Z
  have hc : 0 ≤ c := div_nonneg hz (hz.trans hle)
  have hc' : c ≤ 1 := div_le_one_of_le₀ hle (hz.trans hle)
  have hs : c * Z = z₀ := by
    by_cases h : Z = 0
    · simp [h,show z₀ = 0 by linarith]
    · exact div_mul_cancel₀ _ h
  refine ⟨⟨fun x => c * v.f x, fun x => (c:ℂ) • v.H x,
    ⟨aestronglyMeasurable_const.mul v.hf.1,?_⟩,v.hH.const_smul (c:ℂ),?_,?_,?_,?_⟩⟩
  · filter_upwards [v.hf.2] with x hx
    exact ⟨mul_nonneg hc hx.1,(mul_le_of_le_one_right hc hx.2).trans hc'⟩
  · intro x hx
    apply v.supH
    intro h
    exact hx (by simp [h])
  · rw [Stability.average,integral_const_mul,mul_div_assoc]
    exact (congrArg (fun t => c * t) v.mean).trans hs
  · simp only [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hc,mul_pow]
    rw [integral_const_mul,integral_const_mul,← mul_add]
    have hnon : 0 ≤ (∫ x in cube d R, v.f x ^ 2) + (∫ x, ‖v.H x‖ ^ 2) :=
      add_nonneg (integral_nonneg fun _ => sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)
    refine (mul_le_mul_of_nonneg_right (show c^2 ≤ c by nlinarith) hnon).trans
      ((mul_le_mul_of_nonneg_left v.energy hc).trans_eq ?_)
    rw [mul_left_comm,hs]
  · intro u
    simp only [inner_smul_right,integral_const_mul,← mul_neg,v.weak,mul_assoc]
    rw [Complex.ofReal_mul]

end Packing.RepeatedTrials
