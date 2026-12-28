-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Section 3. Smooth transverse and band-limited axial cutoffs.
module
public import Packing.Core
public import Packing.Stability.Torus

@[expose] public noncomputable section
open MeasureTheory Set
open scoped ContDiff FourierTransform Real

namespace Packing.SmoothCutoff
open Stability

/-- The variation of every admissible kernel is a finite L¹ integral. -/
theorem integrable_variation (κ : Cutoffs) : Integrable (fun x => |deriv κ.K x|) :=
  (SchwartzMap.derivCLM ℝ ℝ κ.K).integrable.abs

/-- Absolute convergence in the angular-frequency convention of `Cutoffs.band`. -/
theorem integrable_band (κ : Cutoffs) (ξ : ℝ) :
    Integrable (fun x : ℝ => (κ.K x : ℂ) * Complex.exp (-Complex.I * ξ * x)) := by
  have hK := κ.K.continuous
  refine κ.K.integrable.mono (Continuous.aestronglyMeasurable (by fun_prop)) ?_
  exact Filter.Eventually.of_forall fun x => by
    simp [Complex.norm_exp, Complex.mul_re, Complex.mul_im]

/-- The input is the squared transverse radius. -/
private def profile (t : ℝ) : ℝ :=
  Real.smoothTransition (((3/8 : ℝ)^2 - t) / ((3/8 : ℝ)^2 - (1/4 : ℝ)^2))

private lemma profile_smooth : ContDiff ℝ ∞ profile := by
  unfold profile
  exact Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub contDiff_id).div_const _)

private lemma profile_near (t : ℝ) (ht : t ≤ (1/4 : ℝ)^2) : profile t = 1 := by
  apply Real.smoothTransition.one_of_one_le
  rw [one_le_div (by norm_num : (0 : ℝ) < (3/8)^2 - (1/4)^2)]
  linarith

private lemma profile_far (t : ℝ) (ht : (3/8 : ℝ)^2 ≤ t) : profile t = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) (by norm_num)

/-- Square modulus as a real Schwartz function via the real inner product. -/
private def powerDensity (f : SchwartzMap ℝ ℂ) : SchwartzMap ℝ ℝ :=
  SchwartzMap.pairing (innerSL ℝ) f f

private lemma powerDensity_apply (f : SchwartzMap ℝ ℂ) (x : ℝ) :
    powerDensity f x = ‖f x‖ ^ 2 := real_inner_self_eq_norm_sq (f x)

private lemma powerDensity_nonneg (f : SchwartzMap ℝ ℂ) (x : ℝ) :
    0 ≤ powerDensity f x := by
  rw [powerDensity_apply]
  exact sq_nonneg _

private lemma mass_pos (f : SchwartzMap ℝ ℂ) (hf : f 0 ≠ 0) :
    0 < ∫ x, powerDensity (𝓕 f) x := by
  have he : (∫ x, powerDensity (𝓕 f) x) = ∫ x, powerDensity f x := by
    simp only [powerDensity_apply, SchwartzMap.integral_norm_sq_fourier]
  rw [he]
  exact integral_pos_of_integrable_nonneg_ne_zero (x := 0) (powerDensity f).continuous
    (powerDensity f).integrable (powerDensity_nonneg f) (by simp [powerDensity_apply, hf])

/-- Mathlib's Fourier variable is in cycles per unit length. A shift by ξ/(2π)
in the bump therefore produces the phase in the angular-frequency integral. -/
private lemma fourier_shift (f : SchwartzMap ℝ ℂ) (ξ x : ℝ) :
    𝓕 (SchwartzMap.compSubConstCLM ℂ (ξ / (2 * π)) f) x =
      Complex.exp (-Complex.I * ξ * x) • 𝓕 f x := by
  let a := ξ / (2 * π)
  have h := congrFun (VectorFourier.fourierIntegral_comp_add_right Real.fourierChar
    volume (innerₗ ℝ) (f : ℝ → ℂ) (-a)) x
  change 𝓕 ((f : ℝ → ℂ) ∘ (fun y => y + -a)) x =
    Real.fourierChar (inner ℝ (-a) x) • 𝓕 f x at h
  rw [Circle.smul_def, Real.fourierChar_apply] at h
  have hphase : 2 * π * inner ℝ (-a) x = -(ξ * x) := by
    change 2 * π * (x * -a) = _
    dsimp [a]
    field_simp
  have he : (↑(-(ξ * x)) : ℂ) * Complex.I = -Complex.I * ξ * x := by
    push_cast
    ring
  rw [hphase, he] at h
  simp only [← sub_eq_add_neg] at h
  exact h

private def radius : ℝ := (1/16) / (2 * π)

private def bump : ContDiffBump (0 : ℝ) :=
  ⟨radius / 2, radius, by unfold radius; positivity, by
    have hr : 0 < radius := by unfold radius; positivity
    linarith⟩

private def seed : SchwartzMap ℝ ℂ :=
  SchwartzMap.postcompCLM Complex.ofRealCLM
    (bump.hasCompactSupport.toSchwartzMap bump.contDiff)

private lemma seed_ne : seed 0 ≠ 0 := by
  change (bump 0 : ℂ) ≠ 0
  rw [bump.one_of_mem_closedBall (Metric.mem_closedBall_self bump.rIn_pos.le)]
  simp

private lemma seed_zero {x : ℝ} (hx : radius ≤ |x|) : seed x = 0 := by
  change (bump x : ℂ) = 0
  rw [bump.zero_of_le_dist (by rw [dist_zero_right, Real.norm_eq_abs]; exact hx)]
  simp

private lemma separated {ξ : ℝ} (hξ : 1/8 < |ξ|) (x : ℝ) :
    inner ℂ (seed x) (seed (x - ξ / (2 * π))) = 0 := by
  have hd : radius + radius < |ξ / (2 * π)| := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
    unfold radius
    rw [← add_div, div_lt_div_iff_of_pos_right (by positivity)]
    linarith
  by_cases hx : radius ≤ |x|
  · rw [seed_zero hx, inner_zero_left]
  · have h := abs_sub x (x - ξ / (2 * π))
    rw [sub_sub_cancel] at h
    rw [seed_zero (show radius ≤ |x - ξ / (2 * π)| by linarith), inner_zero_right]

/-- Translated bumps have disjoint supports outside the specified band.
Plancherel turns their orthogonality into the desired vanishing integral. -/
private lemma raw_band (ξ : ℝ) (hξ : 1/8 < |ξ|) :
    (∫ x, (powerDensity (𝓕 seed) x : ℂ) * Complex.exp (-Complex.I * ξ * x)) = 0 := by
  let g := SchwartzMap.compSubConstCLM ℂ (ξ / (2 * π)) seed
  calc
    _ = ∫ x, inner ℂ (𝓕 seed x) (𝓕 g x) := by
      congr 1
      funext x
      dsimp only [g]
      rw [fourier_shift, inner_smul_right, inner_self_eq_norm_sq_to_K,
        powerDensity_apply, Complex.ofReal_pow, mul_comm]
      rfl
    _ = ∫ x, inner ℂ (seed x) (g x) := SchwartzMap.integral_inner_fourier_fourier seed g
    _ = 0 := by simp only [g, SchwartzMap.compSubConstCLM_apply, separated hξ, integral_zero]

private def rawKernel := powerDensity (𝓕 seed)

private def mass := ∫ x, rawKernel x

private lemma mass_positive : 0 < mass := mass_pos seed seed_ne

/-- Dilate by r and divide by the resulting mass r times the original mass. -/
private def scaled (r : ℝ) (hr : 0 < r) : SchwartzMap ℝ ℝ :=
  (r * mass)⁻¹ • SchwartzMap.compCLMOfContinuousLinearEquiv ℝ
    (ContinuousLinearEquiv.smulLeft (Units.mk0 r⁻¹ (inv_ne_zero hr.ne'))) rawKernel

private lemma scaled_apply {r : ℝ} (hr : 0 < r) (x : ℝ) :
    scaled r hr x = (r * mass)⁻¹ * rawKernel (r⁻¹ * x) := rfl

private lemma scaled_nonneg {r : ℝ} (hr : 0 < r) (x : ℝ) : 0 ≤ scaled r hr x := by
  rw [scaled_apply]
  exact mul_nonneg (inv_nonneg.mpr (mul_pos hr mass_positive).le) (powerDensity_nonneg _ _)

private lemma scaled_probability {r : ℝ} (hr : 0 < r) : (∫ x, scaled r hr x) = 1 := by
  simp_rw [scaled_apply]
  rw [integral_const_mul, Measure.integral_comp_inv_mul_left rawKernel r,
    abs_of_pos hr, smul_eq_mul]
  exact inv_mul_cancel₀ (mul_pos hr mass_positive).ne'

private lemma scaled_band {r : ℝ} (hr : 0 < r) (hr1 : 1 ≤ r) (ξ : ℝ) (hξ : 1/8 < |ξ|) :
    (∫ x, (scaled r hr x : ℂ) * Complex.exp (-Complex.I * ξ * x)) = 0 := by
  have hfreq : 1/8 < |ξ * r| := by
    rw [abs_mul, abs_of_pos hr]
    exact hξ.trans_le (le_mul_of_one_le_right (abs_nonneg _) hr1)
  let F := fun y : ℝ => (rawKernel y : ℂ) * Complex.exp (-Complex.I * (↑(ξ * r) : ℂ) * y)
  have hF : (∫ y, F y) = 0 := raw_band (ξ * r) hfreq
  calc
    _ = ∫ x : ℝ, ((r * mass)⁻¹ : ℝ) * F (r⁻¹ * x) := by
      congr 1
      funext x
      dsimp only [F]
      rw [scaled_apply, Complex.ofReal_mul, mul_assoc]
      congr 2
      push_cast
      field_simp
    _ = 0 := by
      rw [integral_const_mul, Measure.integral_comp_inv_mul_left F r, hF, smul_zero, mul_zero]

private lemma scaled_variation {r : ℝ} (hr : 0 < r) :
    (∫ x, |deriv (scaled r hr) x|) = (r * mass)⁻¹ * ∫ x, |deriv rawKernel x| := by
  have hderiv (x : ℝ) : |deriv (scaled r hr) x| =
      (r * mass)⁻¹ * (r⁻¹ * |deriv rawKernel (r⁻¹ * x)|) := by
    change |deriv (fun y => (r * mass)⁻¹ * rawKernel (r⁻¹ * y)) x| = _
    rw [deriv_const_mul_field, deriv_comp_mul_left r⁻¹ rawKernel, smul_eq_mul,
      abs_mul, abs_mul, abs_of_pos (inv_pos.mpr (mul_pos hr mass_positive)),
      abs_of_pos (inv_pos.mpr hr)]
  simp_rw [hderiv]
  rw [integral_const_mul, integral_const_mul,
    Measure.integral_comp_inv_mul_left (fun y => |deriv rawKernel y|) r, abs_of_pos hr,
    smul_eq_mul, inv_mul_cancel_left₀ hr.ne']

private def cutoffs (r : ℝ) (hr : 0 < r) (hr1 : 1 ≤ r) : Cutoffs where
  P := profile
  smooth := profile_smooth
  rangeP _ := ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  near := profile_near
  far := profile_far
  K := scaled r hr
  positive := scaled_nonneg hr
  probability := scaled_probability hr
  band := scaled_band hr hr1

/-- Section 3. A wider probability density has smaller variation and narrower
Fourier support, with no change to the transverse profile. -/
theorem choose (A : ℝ) (hA : 0 < A) : ∃ κ : Cutoffs, A * variation κ ≤ 1/4 := by
  let D := ∫ x, |deriv rawKernel x|
  have hD : 0 ≤ D := integral_nonneg fun _ => abs_nonneg _
  have hm := mass_positive
  let r := 1 + 4 * A * D / mass
  have hr1 : 1 ≤ r := le_add_of_nonneg_right (by positivity)
  have hr : 0 < r := zero_lt_one.trans_le hr1
  refine ⟨cutoffs r hr hr1, ?_⟩
  change A * (∫ x, |deriv (scaled r hr) x|) ≤ 1/4
  rw [scaled_variation]
  change A * ((r * mass)⁻¹ * D) ≤ 1/4
  have hbound : 4 * A * D ≤ r * mass := by
    dsimp [r]
    rw [add_mul, one_mul, div_mul_cancel₀ _ hm.ne']
    exact le_add_of_nonneg_left hm.le
  field_simp
  linarith

end Packing.SmoothCutoff
