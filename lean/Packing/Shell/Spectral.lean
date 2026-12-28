-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - The Fourier shell estimates for nested domains in Section 2.
module
public import Packing.Shell.Energy

@[expose] public noncomputable section
open MeasureTheory Set Module
open scoped InnerProductSpace
namespace Packing.Shell
variable {d : ℕ} {t : ℝ}

abbrev Trial (n : ℕ) := EuclideanSpace ℂ (Fin n)

def power (u : X d → ℂ) (q : X d) : ℝ := ‖u q‖^2

/-- Inputs from the Dirichlet spectral resolution, unitary Fourier transform
and plane-wave Bessel inequality. The separate density R records just the
removed modes of the outer domain. The coordinates on Y₀ are orthonormal. -/
structure Spectral (F S : Set (X d)) (t : ℝ) where
  n : ℕ
  rank : N F 1 ≤ N S (1-t) + n
  T : Trial n →ₗ[ℂ] (X d → ℂ)
  mass : ∀ v, Integrable (power (T v))
  kinetic : ∀ v, Integrable (fun q => ‖q‖^2 * power (T v) q)
  plancherel : ∀ v, (∫ q, power (T v) q) = ‖v‖^2
  rayleigh : ∀ v, (∫ q, ‖q‖^2 * power (T v) q) ≤ ‖v‖^2
  R : X d → ℝ
  pos : ∀ q, 0 ≤ R q
  removedMass : Integrable R
  removedEnergy : Integrable (fun q => ‖q‖^2 * R q)
  moment : (1-t)*(∫ q, R q) - (∫ q, ‖q‖^2 * R q) = HeatDomain.rieszMean 1 S (1-t)
  bessel : ∀ {k : ℕ} (v : Fin k → Trial n), Orthonormal ℂ v →
    ∀ q, R q + ∑ i, power (T (v i)) q ≤ (2*Real.pi)^(-(d:ℝ)) * vol S

/-- Purely radial normalization in the Weyl term. -/
def RampIntegral (d : ℕ) : Prop :=
  ∀ {t : ℝ}, 0 < t → t < 1/32 → Integrable (@ramp d t) ∧
    (2*Real.pi)^(-(d:ℝ)) * (∫ q : X d, ramp t q) =
      Weyl 1 d * (1-t)^(1+(d:ℝ)/2)

variable {F S : Set (X d)}

/-- Lemma 2.2, leakage for every orthonormal family. -/
theorem Spectral.leakage (D : Spectral F S t) (ht : 0 < t) (ht' : t < 1/32)
    (hI : RampIntegral d) {k : ℕ} (v : Fin k → Trial D.n) (hv : Orthonormal ℂ v) :
    ∑ i, (∫ q, ramp t q * power (D.T (v i)) q) ≤ deficit S (1-t) := by
  obtain ⟨hi, hi'⟩ := hI ht ht'
  have hm := ramp_integrable ht D.removedMass
  have hlow : HeatDomain.rieszMean 1 S (1-t) ≤ (∫ q, ramp t q * D.R q) := by
    rw [← D.moment, ← integral_const_mul,
      ← integral_sub (D.removedMass.const_mul _) D.removedEnergy]
    refine integral_mono ((D.removedMass.const_mul _).sub D.removedEnergy) hm ?_
    intro q
    simp only [← sub_mul]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (D.pos _)
  have hsum := fun i => ramp_integrable ht (D.mass (v i))
  have hub := integral_mono (hm.add (integrable_finsetSum' Finset.univ fun i _ => hsum i))
    (hi.mul_const ((2*Real.pi)^(-(d:ℝ)) * vol S)) (fun q => by
      simp only [Pi.add_apply, Finset.sum_apply, ← Finset.mul_sum, ← mul_add]
      exact mul_le_mul_of_nonneg_left (D.bessel v hv q) (le_max_right _ _))
  simp only [Pi.add_apply, Finset.sum_apply] at hub
  rw [integral_add hm (integrable_finsetSum _ fun i _ => hsum i),
    integral_finsetSum _ (fun i _ => hsum i), integral_mul_const] at hub
  unfold deficit
  linarith [congrArg (fun x => x * vol S) hi']


theorem weighted_integrable (D : Spectral F S t) (v : Trial D.n) :
    Integrable (fun q => weight t q * power (D.T v) q) := by
  have h := D.mass v
  convert h.add (((D.kinetic v).sub h).abs.div_const t) using 1
  ext q
  simp only [weight, Pi.add_apply, Pi.sub_apply]
  rw [add_mul, one_mul, div_mul_eq_mul_div, ← sub_one_mul, abs_mul,
    abs_of_nonneg (show 0 ≤ power (D.T v) q from sq_nonneg _)]

/-- Lemma 2.2, simultaneous bounds on a subspace of the indicated codimension. -/
theorem Spectral.select_codim (D : Spectral F S t) (ht : 0 < t) (ht' : t < 1/32)
    (hI : RampIntegral d) :
    ∃ W : Submodule ℂ (Trial D.n),
      (D.n : ℝ) ≤ deficit S (1-t) / t + finrank ℂ W ∧
      ∀ v ∈ W, ‖v‖^2 / 2 ≤ (∫ q in band d t, power (D.T v) q) ∧
        (∫ q, weight t q * power (D.T v) q) ≤ 5 * ‖v‖^2 := by
  let leak (v : Trial D.n) := ∫ q, ramp t q * power (D.T v) q
  obtain ⟨W, hW, hle⟩ := discard ht leak (D.leakage ht ht' hI)
  have he : finrank ℂ (Trial D.n) = D.n := by simp [Trial]
  rw [he] at hW
  refine ⟨W, hW, fun v hv => ?_⟩
  have hl : leak v ≤ t * ‖v‖^2 := by
    by_cases hz : v = 0
    · simp [hz, leak, power]
    have hn := norm_pos_iff.mpr hz
    let c := (‖v‖ : ℂ)⁻¹
    have hc : ‖c‖ = ‖v‖⁻¹ := by simp [c]
    have h := hle (c • v) (W.smul_mem _ hv) (by rw [norm_smul, hc, inv_mul_cancel₀ hn.ne'])
    have eq : leak (c • v) = ‖c‖^2 * leak v := by
      simp only [leak, power, map_smul, Pi.smul_apply, norm_smul, mul_pow]
      rw [← integral_const_mul]
      congr 1
      ext q
      ring
    rw [eq, hc, inv_pow, inv_mul_le_iff₀ (sq_pos_of_pos hn)] at h
    exact h.trans_eq (mul_comm _ _)
  rw [← D.plancherel v] at hl ⊢
  exact energy_shell ht (D.mass v) (fun _ => sq_nonneg _) (D.kinetic v)
    ((D.rayleigh v).trans_eq (D.plancherel v).symm) hl

/-- Restore the rank lost to the outer modes. -/
theorem Spectral.select (D : Spectral F S t) (ht : 0 < t) (ht' : t < 1/32)
    (hI : RampIntegral d) :
    ∃ W : Submodule ℂ (Trial D.n),
      N F 1 ≤ N S (1-t) + deficit S (1-t) / t + finrank ℂ W ∧
      ∀ v ∈ W, ‖v‖^2 / 2 ≤ (∫ q in band d t, power (D.T v) q) ∧
        (∫ q, weight t q * power (D.T v) q) ≤ 5 * ‖v‖^2 := by
  obtain ⟨W,hw,hs⟩ := D.select_codim ht ht' hI
  exact ⟨W, by linarith [D.rank], hs⟩

end Packing.Shell
