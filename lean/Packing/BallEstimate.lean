-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - The Fourier ball estimate from the physical decomposition in the packing paper, version 1.
module
public import Packing.Core
public import Packing.Decomposition
public import Packing.Shell

@[expose] public noncomputable section
open MeasureTheory Metric
open scoped InnerProductSpace FourierTransform
namespace Packing.BallEstimate
open Shell
variable {d : ℕ}

/-- The complex coordinate embedding preserves both integrability hypotheses. -/
theorem freq_integrability {H : X d → X d} (hi : Integrable H) (h₂ : MemLp H 2) :
    Integrable (fun x => freq (H x)) ∧ MemLp (fun x => freq (H x)) 2 := by
  have hc : Continuous (@freq d) := by unfold freq; fun_prop
  have hm := hc.comp_aestronglyMeasurable hi.aestronglyMeasurable
  have he : ∀ᵐ x ∂volume, ‖freq (H x)‖ ≤ ‖H x‖ := Filter.Eventually.of_forall fun x =>
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (freq_norm_sq _).le
  exact ⟨hi.mono hm he, h₂.mono hm he⟩

private theorem phase_direction (w x v : X d) :
    fderiv ℝ (phase w) x v =
      -Complex.I * ⟪freq ((2*Real.pi) • w), phase w x • freq v⟫_ℂ := by
  have he : fderiv ℝ (phase w) x v = ⟪freq v, testGrad (phase w) x⟫_ℂ := by
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr v]
    simp [map_sum, testGrad, freq, EuclideanSpace.basisFun_apply,
      EuclideanSpace.basisFun_repr, PiLp.inner_apply, RCLike.inner_apply,
      Complex.real_smul, mul_comm]
  have hs (a b : X d) : ⟪freq a, freq b⟫_ℂ = ⟪freq b, freq a⟫_ℂ := by
    simp [PiLp.inner_apply, RCLike.inner_apply, freq, mul_comm]
  rw [he, phase_grad, inner_smul_right, inner_smul_right, hs v]
  ring

/-- Testing with a plane wave gives the scalar transform of the weak divergence.
The unit vector e embeds that scalar in the target of fieldTransform. -/
private theorem divergence_power_eq {G : X d → X d} {g : X d → ℝ}
    (hi : Integrable (fun x => freq (G x)))
    (hdiv : ∀ φ : X d → ℂ, ContDiff ℝ 1 φ →
      (∫ x, fderiv ℝ φ x (G x)) = -(∫ x, g x • φ x))
    (e : Trial d) (he : ‖e‖ = 1) (ξ : X d) :
    power (divergence (fieldTransform (fun x => freq (G x)))) ξ =
      ‖fieldTransform (fun x => g x • e) ξ‖^2 := by
  let w := (2*Real.pi)⁻¹ • ξ
  have hw : (2*Real.pi) • w = ξ := smul_inv_smul₀ (by positivity) _
  have hint : Integrable (fun x => phase w x • freq (G x)) := by
    simpa only [Circle.smul_def, Real.fourierChar_apply, mul_neg, neg_mul, phase] using
      (Real.fourierIntegral_convergent_iff w).mpr hi
  have ht : Complex.I * ⟪freq ξ, 𝓕 (fun x => freq (G x)) w⟫_ℂ =
      ∫ x, g x • phase w x := by
    have h := hdiv _ (phase_diff w)
    simp_rw [phase_direction, hw] at h
    rw [integral_const_mul, integral_inner hint, neg_mul, neg_inj] at h
    rw [Real.fourier_eq']
    exact h
  have hscalar : 𝓕 (fun x => g x • e) w = (∫ x, g x • phase w x) • e := by
    rw [Real.fourier_eq', ← integral_smul_const]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    change phase w x • g x • e = (g x • phase w x) • e
    rw [smul_comm, smul_assoc]
  rw [power, divergence, fieldTransform, fieldTransform, inner_smul_right_eq_smul,
    hscalar, ← ht]
  simp only [w, norm_smul, norm_mul, Complex.norm_I, one_mul, he, mul_one]

/-- Plancherel for the part with square-integrable weak divergence. -/
theorem divergence_energy (hd : 2 ≤ d) {G : X d → X d} {g : X d → ℝ}
    (hi : Integrable (fun x => freq (G x))) (hg : Integrable g) (hg₂ : MemLp g 2)
    (hdiv : ∀ φ : X d → ℂ, ContDiff ℝ 1 φ →
      (∫ x, fderiv ℝ φ x (G x)) = -(∫ x, g x • φ x)) :
    Integrable (power (divergence (fieldTransform (fun x => freq (G x))))) ∧
    (∫ ξ, power (divergence (fieldTransform (fun x => freq (G x)))) ξ) ≤ ∫ x, (g x)^2 := by
  let e : Trial d := EuclideanSpace.single ⟨0, by omega⟩ 1
  have he : ‖e‖ = 1 := by simp [e]
  have h₁ : Integrable (fun x => g x • e) := hg.smul_const e
  have h₂ : MemLp (fun x => g x • e) 2 :=
    hg₂.mono h₁.aestronglyMeasurable (Filter.Eventually.of_forall fun x => by
      simp [norm_smul, he])
  rw [funext (divergence_power_eq hi hdiv e he)]
  simpa only [norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs] using
    field_energy _ h₁ h₂

private theorem divergence_sub {H G : X d → Trial d} (hi : Integrable H) (hg : Integrable G)
    (ξ : X d) :
    divergence (fieldTransform (H - G)) ξ =
      divergence (fieldTransform H) ξ - divergence (fieldTransform G) ξ := by
  have hsub (w : X d) : 𝓕 (H - G) w = 𝓕 H w - 𝓕 G w := by
    simp only [Real.fourier_eq, Pi.sub_apply, smul_sub]
    exact integral_sub ((Real.fourierIntegral_convergent_iff w).mpr hi)
      ((Real.fourierIntegral_convergent_iff w).mpr hg)
  simp only [divergence, fieldTransform, hsub, smul_sub, inner_sub_right, mul_sub]

private theorem power_split {H G : X d → Trial d} (hi : Integrable H) (hg : Integrable G)
    {s : ℝ} (ξ : X d) (hξ : ξ ∈ closedBall 0 s) :
    power (divergence (fieldTransform H)) ξ ≤
      2 * (s^2 * ‖fieldTransform (H-G) ξ‖^2 + power (divergence (fieldTransform G)) ξ) := by
  have hab (a b : ℂ) : ‖a‖^2 ≤ 2 * (‖a-b‖^2 + ‖b‖^2) := by
    have hu := norm_add_le (a-b) b
    rw [sub_add_cancel] at hu
    exact (pow_le_pow_left₀ (norm_nonneg _) hu 2).trans (by
      nlinarith [sq_nonneg (‖a-b‖ - ‖b‖)])
  have hnorm : ‖ξ‖ ≤ s := by simpa [mem_closedBall] using hξ
  have hr : power (divergence (fieldTransform (H-G))) ξ ≤ s^2 * ‖fieldTransform (H-G) ξ‖^2 :=
    (divergence_bound _ ξ).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) hnorm 2) (sq_nonneg _))
  rw [power, divergence_sub hi hg] at hr
  exact (hab _ (divergence (fieldTransform G) ξ)).trans
    (mul_le_mul_of_nonneg_left (add_le_add_left hr _) (by norm_num))

/-- The two terms in the split each contribute at most sB before the factor two. -/
theorem ball_bound {H G : X d → Trial d} {B s : ℝ} (hs : 0 < s)
    (hi : Integrable H) (h₂ : MemLp H 2) (hg : Integrable G) (hg₂ : MemLp G 2)
    (hr : (∫ x, ‖(H-G) x‖^2) ≤ B / s)
    (hgi : Integrable (power (divergence (fieldTransform G))))
    (hge : (∫ ξ, power (divergence (fieldTransform G)) ξ) ≤ s * B) :
    IntegrableOn (power (divergence (fieldTransform H))) (closedBall 0 s) ∧
    (∫ ξ in closedBall 0 s, power (divergence (fieldTransform H)) ξ) ≤ 4 * B * s := by
  obtain ⟨hri,hre⟩ := field_energy (H-G) (hi.sub hg) (h₂.sub hg₂)
  let f (ξ : X d) := 2 * (s^2 * ‖fieldTransform (H-G) ξ‖^2 +
    power (divergence (fieldTransform G)) ξ)
  have hf : Integrable f := ((hri.const_mul (s^2)).add hgi).const_mul 2
  have hpos (ξ) : 0 ≤ f ξ := by unfold f power; positivity
  have hlocal : IntegrableOn (power (divergence (fieldTransform H))) (closedBall 0 s) := by
    refine hf.integrableOn.mono' ((measure_field H hi).norm.pow_const 2).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with ξ hξ
    rw [Real.norm_of_nonneg (show 0 ≤ power (divergence (fieldTransform H)) ξ from sq_nonneg _)]
    exact power_split hi hg ξ hξ
  refine ⟨hlocal, ?_⟩
  have hle := setIntegral_mono_on hlocal hf.integrableOn measurableSet_closedBall
    (power_split hi hg)
  refine hle.trans ((setIntegral_le_integral hf (Filter.Eventually.of_forall hpos)).trans ?_)
  have hr' : s^2 * (∫ ξ, ‖fieldTransform (H-G) ξ‖^2) ≤ s * B :=
    (mul_le_mul_of_nonneg_left (hre.trans hr) (sq_nonneg s)).trans_eq (by field_simp)
  unfold f
  rw [integral_const_mul, integral_add (hri.const_mul _) hgi, integral_const_mul]
  linarith

/-- The constant in the ball estimate can be taken to be four, uniformly in d. -/
theorem growth_four (hd : 2 ≤ d) {H : X d → X d} {B : ℝ} (h : Lines.Decomposition H B) :
    Integrable (fun x => freq (H x)) ∧ MemLp (fun x => freq (H x)) 2 ∧
    BallGrowth (4 * B) (power (divergence (fieldTransform (fun x => freq (H x))))) := by
  obtain ⟨hi,h₂,hdec⟩ := h
  obtain ⟨hHi,hH₂⟩ := freq_integrability hi h₂
  refine ⟨hHi,hH₂,fun s hs => ?_⟩
  obtain ⟨G,g,hGi,hG₂,hgi,hg₂,hdiv,hr,he⟩ := hdec s hs
  obtain ⟨hFi,hF₂⟩ := freq_integrability hGi hG₂
  obtain ⟨hi',he'⟩ := divergence_energy hd hFi hgi hg₂ hdiv
  refine ball_bound hs hHi hH₂ hFi hF₂ ?_ hi' (he'.trans he)
  have hsub (a b : X d) : freq a - freq b = freq (a-b) := by
    ext i
    simp [freq]
  simpa only [Pi.sub_apply, hsub, freq_norm_sq] using hr

end Packing.BallEstimate

namespace Packing.Lines

/-- Section 4, the Fourier ball estimate (4.3) from the physical decomposition. -/
theorem growth {d : ℕ} (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (H : X d → X d) (B : ℝ), 0 ≤ B → Decomposition H B →
      Integrable (fun x => Shell.freq (H x)) ∧ MemLp (fun x => Shell.freq (H x)) 2 ∧
      Shell.BallGrowth (C*B)
        (Shell.power (Shell.divergence (Shell.fieldTransform (fun x => Shell.freq (H x))))) :=
  ⟨4, by norm_num, fun _ _ _ h => BallEstimate.growth_four hd h⟩

end Packing.Lines
