-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - The Fourier shell estimates for nested domains in Section 2.
module
public import Packing.Shell.Spectral
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.MeasureTheory.Function.Lp.Norm

@[expose] public noncomputable section
open MeasureTheory Set Module
open scoped InnerProductSpace
namespace Packing.Shell
variable {d : ℕ} {t : ℝ}

open scoped FourierTransform ComplexConjugate
variable {S : Set (X d)}

abbrev Hspace (S : Set (X d)) := Lp ℂ 2 (volume.restrict S)

def plane (q x : X d) : ℂ :=
  (Real.sqrt ((2*Real.pi)^(-(d:ℝ))) : ℂ) * Complex.exp ((⟪q,x⟫_ℝ : ℂ) * Complex.I)

theorem plane_norm (q x : X d) : ‖plane q x‖^2 = (2*Real.pi)^(-(d:ℝ)) := by
  rw [plane, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)]

theorem plane_mem (hb : Bornology.IsBounded S) (q : X d) :
    MemLp (plane q) 2 (volume.restrict S) := by
  have hc : Continuous (plane q) := by unfold plane; fun_prop
  rw [memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable]
  simp_rw [plane_norm]
  exact integrableOn_const hb.measure_lt_top.ne

open Classical in
def wave (S : Set (X d)) (q : X d) : Hspace S :=
  if hb : Bornology.IsBounded S then (plane_mem hb q).toLp _ else 0

theorem wave_norm (hb : Bornology.IsBounded S) (q : X d) :
    ‖wave S q‖^2 = (2*Real.pi)^(-(d:ℝ)) * vol S := by
  have hw : wave S q =ᵐ[volume.restrict S] plane q := by
    rw [wave, dite_eq_left hb]
    exact (plane_mem hb q).coeFn_toLp
  have h : ⟪wave S q,wave S q⟫_ℂ =
      ∫ _x in S, (((2*Real.pi)^(-(d:ℝ)) : ℝ) : ℂ) := by
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hw] with x hx
    rw [hx, inner_self_eq_norm_sq_to_K]
    change (‖plane q x‖ : ℂ)^2 = _
    rw [← Complex.ofReal_pow, plane_norm]
  rw [inner_self_eq_norm_sq_to_K, setIntegral_const] at h
  change (‖wave S q‖ : ℂ)^2 = _ at h
  rw [← Complex.ofReal_pow] at h
  apply Complex.ofReal_injective
  simpa [Complex.real_smul, vol, measureReal_def, mul_comm] using h

/-- Plane-wave evaluation, in the paper's angular frequency convention. -/
def transform (S : Set (X d)) : Hspace S →ₗ[ℂ] (X d → ℂ) :=
  LinearMap.pi fun q => innerₛₗ ℂ (wave S q)


/-- Convert from angular frequency to the Fourier convention with 2π. -/
theorem transform_eq (hs : IsOpen S) (hb : Bornology.IsBounded S)
    (f : Hspace S) (q : X d) :
    transform S f q = (Real.sqrt ((2*Real.pi)^(-(d:ℝ))) : ℂ) *
      𝓕 (S.indicator (⇑f)) ((2*Real.pi)⁻¹ • q) := by
  have hw : wave S q =ᵐ[volume.restrict S] plane q := by
    rw [wave, dite_eq_left hb]
    exact (plane_mem hb q).coeFn_toLp
  change ⟪wave S q,f⟫_ℂ = _
  rw [L2.inner_def, Real.fourier_eq', ← integral_const_mul, ← integral_indicator hs.measurableSet]
  have he (x : X d) :
      -2 * Real.pi * ⟪x, (2*Real.pi)⁻¹ • q⟫_ℝ = -⟪q,x⟫_ℝ := by
    rw [real_inner_smul_right, real_inner_comm x q]
    field_simp
  refine integral_congr_ae ?_
  have ha := (ae_restrict_iff' hs.measurableSet).mp hw
  filter_upwards [ha] with x hx
  by_cases h : x ∈ S
  · rw [indicator_of_mem h, indicator_of_mem h, hx h, he, RCLike.inner_apply']
    simp [plane, ← Complex.exp_conj, mul_assoc]
  simp [indicator_of_notMem h]

theorem transform_power (hs : IsOpen S) (hb : Bornology.IsBounded S) (f : Hspace S) :
    Integrable (power (transform S f)) ∧ (∫ q, power (transform S f) q) = ‖f‖^2 := by
  let g := S.indicator (⇑f)
  have hfin : IsFiniteMeasure (volume.restrict S) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hb.measure_lt_top⟩
  have hi : Integrable g :=
    (integrable_indicator_iff hs.measurableSet).mpr ((Lp.memLp f).integrable (by norm_num))
  have h₂ : MemLp g 2 := (memLp_indicator_iff_restrict
    hs.measurableSet.nullMeasurableSet).mpr (Lp.memLp f)
  have he : power (transform S f) =
      fun q => (2*Real.pi)^(-(d:ℝ)) * ‖𝓕 g ((2*Real.pi)⁻¹ • q)‖^2 := by
    ext q
    simp only [power, transform_eq hs hb, norm_mul, mul_pow, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity : 0 ≤
        (2*Real.pi)^(-(d:ℝ))), g]
  rw [he]
  constructor
  · have h := hi.memLp_fourier_two h₂
    exact (((memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h).comp_smul
      (by positivity : (2*Real.pi)⁻¹ ≠ 0)).const_mul _
  rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume
    (fun q => ‖𝓕 g q‖^2) (by positivity : 0 ≤ 2*Real.pi), hi.integral_norm_fourier_sq_eq h₂,
    integral_norm_sq_eq_toReal_eLpNorm_sq h₂.aestronglyMeasurable,
    eLpNorm_indicator_eq_eLpNorm_restrict hs.measurableSet.nullMeasurableSet,
    Lp.norm_def, Real.rpow_neg (by positivity), Real.rpow_natCast, smul_eq_mul]
  have hd : finrank ℝ (X d) = d := by simp [X, HeatDomain.Space]
  rw [hd, inv_mul_cancel_left₀ (by positivity)]

end Packing.Shell
