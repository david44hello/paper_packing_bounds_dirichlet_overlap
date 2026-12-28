-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - The Fourier shell estimates for nested domains in Section 2.
module
public import Packing.Shell.Modes
import TauCeti.Analysis.Fourier.LpSpace

@[expose] public noncomputable section
open MeasureTheory Set Module
open scoped InnerProductSpace
namespace Packing.Shell
variable {d : ℕ} {t : ℝ}

open scoped FourierTransform ComplexConjugate ContDiff
variable {S F : Set (X d)}

/-- Embed a real frequency in the complex Euclidean space. -/
def freq (ξ : X d) : Trial d := WithLp.toLp 2 (fun i => (ξ i : ℂ))

theorem freq_norm_sq (ξ : X d) : ‖freq ξ‖^2 = ‖ξ‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  simp [freq]

/-- Fourier multiplier of a divergence. H includes the Fourier normalization. -/
def divergence (H : X d → Trial d) (ξ : X d) : ℂ := Complex.I * ⟪freq ξ, H ξ⟫_ℂ


def testGrad (φ : X d → ℂ) (x : X d) : Trial d :=
  WithLp.toLp 2 fun i => fderiv ℝ φ x (EuclideanSpace.single i 1)

/-- Weak gradient of a boundedly supported function and its zero extension.
Compact support of both entries permits testing with arbitrary C¹ functions. -/
def WeakGradient (u : X d → ℂ) (G : X d → Trial d) : Prop :=
  Integrable G ∧ MemLp G 2 ∧
  ∀ φ : X d → ℂ, ContDiff ℝ 1 φ →
    (∫ x, φ x • G x) = -(∫ x, u x • testGrad φ x)

def phase (w x : X d) : ℂ := Complex.exp ((-2*Real.pi * ⟪x,w⟫_ℝ : ℝ) * (Complex.I : ℂ))

def phaseMap (w : X d) : X d →L[ℝ] ℂ :=
  Complex.I • ((-2*Real.pi : ℝ) • (Complex.ofRealCLM.comp (innerSL ℝ w)))

theorem phase_eq (w x : X d) : phase w x = Complex.exp (phaseMap w x) := by
  simp [phase, phaseMap, real_inner_comm x w, Complex.real_smul, mul_comm]

theorem phase_diff (w : X d) : ContDiff ℝ 1 (phase w) := by
  rw [funext (phase_eq w)]
  fun_prop

theorem phase_grad (w x : X d) :
    testGrad (phase w) x = (phase w x * -Complex.I) • freq ((2*Real.pi) • w) := by
  have h : HasFDerivAt (phase w) (phase w x • phaseMap w) x := by
    rw [funext (phase_eq w)]
    exact (phaseMap w).hasFDerivAt.cexp
  ext i
  simp [testGrad, h.fderiv, phaseMap, freq, EuclideanSpace.inner_single_right, Complex.real_smul]
  ring

theorem WeakGradient.fourier {u : X d → ℂ} {G : X d → Trial d} (hg : WeakGradient u G)
    (w : X d) :
    𝓕 G w = (Complex.I * 𝓕 u w) • freq ((2*Real.pi) • w) := by
  have h := hg.2.2 _ (phase_diff w)
  rw [Real.fourier_eq', Real.fourier_eq']
  change (∫ x, phase w x • G x) = (Complex.I * ∫ x, phase w x • u x) • _
  rw [h]
  simp_rw [phase_grad, smul_smul, smul_eq_mul]
  rw [integral_smul_const]
  simp_rw [show ∀ x, u x * (phase w x * -Complex.I) = -Complex.I * (phase w x * u x)
    from fun x => by ring, integral_const_mul]
  simp

/-- In Fourier variables the physical field picks up one more factor of
(2π)^(-d/2) than the unitary transform. -/
def fieldTransform (H : X d → Trial d) (ξ : X d) : Trial d :=
  ((2*Real.pi)^d : ℝ)⁻¹ • 𝓕 H ((2*Real.pi)⁻¹ • ξ)

theorem measure_field (H : X d → Trial d) (hi : Integrable H) :
    Measurable (divergence (fieldTransform H)) := by
  have hf : Continuous (fieldTransform H) := by
    have h := hi.continuous_fourier
    unfold fieldTransform
    fun_prop
  have he : Continuous (@freq d) := by unfold freq; fun_prop
  unfold divergence
  fun_prop

theorem field_energy (H : X d → Trial d) (hi : Integrable H) (h₂ : MemLp H 2) :
    Integrable (fun ξ => ‖fieldTransform H ξ‖^2) ∧
    (∫ ξ, ‖fieldTransform H ξ‖^2) ≤ ∫ x, ‖H x‖^2 := by
  have hh := hi.memLp_fourier_two h₂
  simp only [fieldTransform, norm_smul, mul_pow]
  constructor
  · exact (((memLp_two_iff_integrable_sq_norm hh.aestronglyMeasurable).mp hh).comp_smul
      (by positivity : (2*Real.pi)⁻¹ ≠ 0)).const_mul _
  rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume
    (fun q => ‖𝓕 H q‖^2) (by positivity : 0 ≤ 2*Real.pi),
    hi.integral_norm_fourier_sq_eq h₂, smul_eq_mul, show finrank ℝ (X d) = d by
      simp [X, HeatDomain.Space], Real.norm_of_nonneg (by positivity), ← mul_assoc]
  have h : 1 ≤ (2*Real.pi)^d := one_le_pow₀ (by linarith [Real.pi_gt_three])
  refine mul_le_of_le_one_left (integral_nonneg (fun x => sq_nonneg _)) ?_
  rw [← mul_pow, sq, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]
  exact inv_le_one_of_one_le₀ h

/-- The conjugate of a mode times its normalized phase, extended by zero. -/
def tested (S : Set (X d)) (u : Hspace S) (p x : X d) :=
  plane p x * conj (S.indicator (⇑u) x)

theorem tested_fourier (hs : IsOpen S) (hb : Bornology.IsBounded S)
    (u : Hspace S) (p w : X d) :
    𝓕 (tested S u p) w = conj (transform S u (p - (2*Real.pi) • w)) := by
  rw [transform_eq hs hb, Real.fourier_eq', Real.fourier_eq', ← integral_const_mul,
    ← integral_conj]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  have h : -2*Real.pi * ⟪x,(2*Real.pi)⁻¹ • (p-(2*Real.pi) • w)⟫_ℝ =
      -⟪p,x⟫_ℝ + 2*Real.pi * ⟪x,w⟫_ℝ := by
    rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right, real_inner_comm x p]
    field_simp
    ring
  dsimp only
  rw [h]
  simp only [tested, plane, smul_eq_mul, map_mul, ← Complex.exp_conj,
    Complex.conj_ofReal, Complex.conj_I]
  push_cast
  rw [show ((-(⟪p,x⟫_ℝ : ℂ) + 2*Real.pi * (⟪x,w⟫_ℝ : ℂ)) * -Complex.I) =
    ((-2*Real.pi * (⟪x,w⟫_ℝ : ℂ)) * Complex.I) + (⟪p,x⟫_ℝ : ℂ) * Complex.I by ring,
    Complex.exp_add]
  ring


theorem tested_integral (hs : IsOpen S) (hb : Bornology.IsBounded S) (u : Hspace S) (p : X d) :
    (∫ x, tested S u p x) = conj (transform S u p) := by
  simpa [Real.fourier_eq'] using tested_fourier hs hb u p 0

/-- What is needed from div H = 1 on F. Both the test gradient and the field
are zero-extended. The pairing is a physical-space identity. -/
def WeakPairing (M : Modes F S t) (H : X d → Trial d) : Prop :=
  Integrable H ∧ MemLp H 2 ∧
    ∀ v p, ∃ G, WeakGradient (tested S (M.first v) p) G ∧
      (∫ x, ⟪G x, H x⟫_ℂ) = -conj (∫ x, tested S (M.first v) p x)

private theorem field_product (hs : IsOpen S) (hb : Bornology.IsBounded S)
    {H G : X d → Trial d} {u : Hspace S} {p : X d}
    (hg : WeakGradient (tested S u p) G) (ξ : X d) :
    divergence (fieldTransform H) ξ * transform S u (p-ξ) =
      -(((2*Real.pi)^d : ℝ)⁻¹ : ℂ) *
        ⟪𝓕 G ((2*Real.pi)⁻¹ • ξ), 𝓕 H ((2*Real.pi)⁻¹ • ξ)⟫_ℂ := by
  rw [hg.fourier, tested_fourier hs hb,
    smul_inv_smul₀ (by positivity : (2:ℝ)*Real.pi ≠ 0),
    inner_smul_left, divergence, fieldTransform, inner_smul_right_eq_smul]
  simp [Complex.real_smul]
  ring

theorem WeakPairing.identity {M : Modes F S t} {H : X d → Trial d}
    (h : WeakPairing M H) (hs : IsOpen S) (hb : Bornology.IsBounded S) :
    M.Identity (divergence (fieldTransform H)) := by
  obtain ⟨hi,hh,h⟩ := h
  intro v p
  obtain ⟨G,hg,he⟩ := h v p
  rw [tested_integral hs hb, starRingEnd_self_apply] at he
  let g := fun w => ⟪𝓕 G w, 𝓕 H w⟫_ℂ
  have heq : (∫ w, g w) = -transform S (M.first v) p :=
    (hg.1.integral_inner_fourier_fourier hg.2.1 hi hh).trans he
  have hG := hg.1.memLp_fourier_two hg.2.1
  have hH := hi.memLp_fourier_two hh
  have hg' : Integrable g := by
    apply (L2.integrable_inner (𝕜 := ℂ) (hG.toLp _) (hH.toLp _)).congr
    filter_upwards [hG.coeFn_toLp, hH.coeFn_toLp] with w hw hw'
    simp only [hw, hw', g]
  simp_rw [field_product (H := H) hs hb hg]
  constructor
  · exact (hg'.comp_smul (by positivity : (2*Real.pi)⁻¹ ≠ 0)).const_mul _
  rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume g
    (by positivity : 0 ≤ 2*Real.pi), heq, show finrank ℝ (X d) = d by simp [X, HeatDomain.Space],
    Complex.real_smul]
  push_cast
  field_simp


theorem WeakGradient.kinetic {u : Hspace S} {G : X d → Trial d}
    (hg : WeakGradient (S.indicator (⇑u)) G)
    (hs : IsOpen S) (hb : Bornology.IsBounded S) :
    Integrable (fun q => ‖q‖^2 * power (transform S u) q) ∧
    (∫ q, ‖q‖^2 * power (transform S u) q) = ∫ x, ‖G x‖^2 := by
  have he : (fun q => ‖q‖^2 * power (transform S u) q) =
      fun q => ((2*Real.pi)^d : ℝ)⁻¹ * ‖𝓕 G ((2*Real.pi)⁻¹ • q)‖^2 := by
    ext q
    rw [hg.fourier, norm_smul, norm_mul, Complex.norm_I, one_mul,
      smul_inv_smul₀ (by positivity : (2:ℝ)*Real.pi ≠ 0), mul_pow _ _ 2, freq_norm_sq,
      power, transform_eq hs hb, norm_mul, mul_pow _ _ 2, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity),
      Real.rpow_neg (by positivity), Real.rpow_natCast]
    ring
  have h := hg.1.memLp_fourier_two hg.2.1
  rw [he]
  constructor
  · exact (((memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h).comp_smul
      (by positivity : (2*Real.pi)⁻¹ ≠ 0)).const_mul _
  rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume
    (fun q => ‖𝓕 G q‖^2) (by positivity : 0 ≤ 2*Real.pi),
    hg.1.integral_norm_fourier_sq_eq hg.2.1, smul_eq_mul, show finrank ℝ (X d) = d by
      simp [X, HeatDomain.Space], inv_mul_cancel_left₀ (by positivity)]

/-- Data purely on the domain side. The first list lies in the energy-one
Rayleigh subspace and the second has the individual energies through 1-t.
Both lists are represented in L²(S). -/
structure DomainModes (F S : Set (X d)) (t : ℝ) where
  first : Trial (HeatDomain.count F 1) →ₗᵢ[ℂ] Hspace S
  second : Fin (HeatDomain.count S (1-t)) → Hspace S
  orth : Orthonormal ℂ second
  rayleigh : ∀ v, ∃ G, WeakGradient (S.indicator (⇑(first v))) G ∧
    (∫ x, ‖G x‖^2) ≤ ‖v‖^2
  modes : ∀ i, ∃ G, WeakGradient (S.indicator (⇑(second i))) G ∧
    (∫ x, ‖G x‖^2) = HeatDomain.eigenvalue S i

def DomainModes.toModes (M : DomainModes F S t) (hs : IsOpen S) (hb : Bornology.IsBounded S) :
    Modes F S t where
  first := M.first
  second := M.second
  orth := M.orth
  kinetic v := by
    obtain ⟨G,hg,_⟩ := M.rayleigh v
    exact (hg.kinetic (u := M.first v) hs hb).1
  rayleigh v := by
    obtain ⟨G,hg,hl⟩ := M.rayleigh v
    exact (hg.kinetic (u := M.first v) hs hb).2.trans_le hl
  kinetic2 i := by
    obtain ⟨G,hg,_⟩ := M.modes i
    exact (hg.kinetic (u := M.second i) hs hb).1
  energy2 i := by
    obtain ⟨G,hg,he⟩ := M.modes i
    exact (hg.kinetic (u := M.second i) hs hb).2.trans he

end Packing.Shell
