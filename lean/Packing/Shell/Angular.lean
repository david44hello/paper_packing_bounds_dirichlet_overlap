-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - The Fourier shell estimates for nested domains in Section 2.
module
public import Packing.Shell.Geometry

@[expose] public noncomputable section
open MeasureTheory Set Module
open scoped InnerProductSpace
namespace Packing.Shell
variable {d : ℕ} {t : ℝ}

def ell (t : ℝ) := Real.log (Real.exp 1/t)

theorem ell_ge (ht : 0 < t) (ht' : t < 1/32) : 1 ≤ ell t := by
  rw [ell, Real.log_div (by positivity) ht.ne', Real.log_exp]
  linarith [Real.log_nonpos ht.le (by linarith : t ≤ 1)]

/-- A single cutoff covers the ranges in both angular and chord summation. -/
theorem scale_count (ht : 0 < t) (ht' : t < 1/32) :
    ∃ n : ℕ, 64 ≤ 4^n * t ∧ (4*n+1 : ℝ) ≤ 32 * ell t := by
  have h4 : 1 ≤ Real.log 4 := by linarith [Real.log_four_eq, Real.log_two_gt_d9]
  have h64 : Real.log 64 ≤ 5 := by
    rw [show (64:ℝ) = 2^6 by norm_num, Real.log_pow]
    norm_num
    linarith [Real.log_two_lt_d9]
  let n := ⌈Real.log (64/t)⌉₊
  have hn : Real.log (64/t) ≤ n := Nat.le_ceil _
  have hn' : (n:ℝ) < Real.log (64/t) + 1 := Nat.ceil_lt_add_one
    (Real.log_nonneg ((one_le_div ht).mpr (by linarith)))
  refine ⟨n, ?_, ?_⟩
  · rw [← div_le_iff₀ ht, ← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow]
    exact hn.trans (le_mul_of_one_le_right (by positivity) h4)
  have hh := ell_ge ht ht'
  unfold ell at *
  rw [Real.log_div (by positivity) ht.ne', Real.log_exp] at hh ⊢
  rw [Real.log_div (by positivity) ht.ne'] at hn'
  linarith

theorem inv_le_one (ht : 0 < t) (q : X d) : (weight t q)⁻¹ ≤ 1 :=
  inv_le_one_of_one_le₀ (by unfold weight; exact le_add_of_nonneg_right (by positivity))

theorem inv_le_ratio (ht : 0 < t) {q : X d} {z : ℝ} (hz : 0 < z)
    (hq : z ≤ |‖q‖^2 - 1|) : (weight t q)⁻¹ ≤ t/z := by
  rw [inv_le_iff_one_le_mul₀ (weight_pos ht q)]
  unfold weight
  field_simp
  linarith

private theorem estimate_integral {s : Set (X d)} {f : X d → ℝ} {b : ℝ}
    (hs : MeasurableSet s) (hfin : volume s ≠ ⊤) (hi : IntegrableOn f s)
    (h : ∀ q ∈ s, f q ≤ b) : (∫ q in s, f q) ≤ volume.real s * b := by
  simpa [setIntegral_const] using setIntegral_mono_on hi
    (integrableOn_const (C := b) hfin) hs h

theorem J_le_volume (ht : 0 < t) (ht' : t < 1/32) (ξ : X d) :
    J t ξ ≤ volume.real (band d t) := by
  simpa [J] using estimate_integral band_measurable (band_compact ht').measure_lt_top.ne
    (inv_integrable ht ht' ξ) (fun p _ => inv_le_one ht _)

theorem J_far (hd : 2 ≤ d) (ht : 0 < t) (ht' : t < 1/32)
    {ξ : X d} (hx : 4 < ‖ξ‖) :
    J t ξ ≤ 8 * annConst (X d) * t^2 / ‖ξ‖^2 := by
  have hx' : 0 < ‖ξ‖ := by linarith
  have h (p) (hp : p ∈ band d t) : (weight t (p-ξ))⁻¹ ≤ t / (‖ξ‖^2/8) := by
    apply inv_le_ratio ht (by positivity)
    have he : ‖ξ‖ / 2 ≤ ‖p-ξ‖ := by
      linarith [norm_sub_norm_le ξ p, norm_sub_rev ξ p, band_norm ht' hp]
    nlinarith [le_abs_self (‖p-ξ‖^2 - 1), pow_le_pow_left₀ (by positivity) he 2]
  exact (estimate_integral band_measurable (band_compact ht').measure_lt_top.ne
    (inv_integrable ht ht' ξ) h).trans ((mul_le_mul_of_nonneg_right (band_volume hd ht ht')
    (by positivity)).trans_eq (by ring))

/-- Bound the first layer and the increments as the allowed deviation is
multiplied by four. -/
theorem layer_estimates (hd : 2 ≤ d) (ht : 0 < t) (ht' : t < 1/32)
    {ξ : X d} (hx : 0 < ‖ξ‖) :
    let A := overlapConst d * t
    let I := fun z => ∫ p in tube t ξ z, (weight t (p-ξ))⁻¹
    I t ≤ A * sectionFactor d (t/‖ξ‖) ∧
    ∀ z ≥ t, I (4*z) - I z ≤ A * sectionFactor d (4*z/‖ξ‖) * (t/z) := by
  have hi (z) := (inv_integrable ht ht' ξ).mono_set (show tube t ξ z ⊆ band d t from
    inter_subset_left)
  have hf (z) : volume (tube t ξ z) ≠ ⊤ := measure_ne_top_of_subset (show tube t ξ z ⊆ band d t from inter_subset_left)
    (band_compact ht').measure_lt_top.ne
  constructor
  · have h := estimate_integral (tube_measurable ξ t) (hf t) (hi t) (fun p _ => inv_le_one ht _)
    rw [mul_one] at h
    exact h.trans (tube_volume hd ht ht' hx le_rfl)
  intro z hz
  have hz' := ht.trans_le hz
  have hsub : tube t ξ z ⊆ tube t ξ (4*z) :=
    fun p hp => ⟨hp.1, le_trans hp.2 (show z ≤ 4*z by linarith)⟩
  dsimp
  rw [← setIntegral_sdiff (tube_measurable ξ z) (hi _) hsub]
  refine (estimate_integral ((tube_measurable ξ (4*z)).diff (tube_measurable ξ z))
    (measure_ne_top_of_subset sdiff_subset (hf _)) ((hi _).mono_set sdiff_subset)
    (fun p hp => inv_le_ratio ht hz' (le_of_not_ge (fun h => hp.2 ⟨hp.1.1,h⟩)))).trans ?_
  exact mul_le_mul_of_nonneg_right ((measureReal_mono sdiff_subset (hf _)).trans
    (tube_volume hd ht ht' hx (by linarith))) (by positivity)

theorem sum_layers {A s : ℝ} (ht : 0 < t) (hs : 0 < s)
    (I : ℝ → ℝ) (hi : I t ≤ A * sectionFactor d (t/s))
    (hstep : ∀ z ≥ t, I (4*z) - I z ≤ A * sectionFactor d (4*z/s) * (t/z)) (n : ℕ) :
    I (4^n*t) ≤ if d = 2 then (5 - 4 / 2^n) * A * Real.sqrt (t/s)
      else (4*n+1 : ℝ) * A * (t/s) := by
  induction n with
  | zero =>
    simpa [show (5:ℝ)-4 = 1 by norm_num, sectionFactor, apply_ite (fun x => A * x)] using hi
  | succ n ih =>
    have h₁ : 1 ≤ (4:ℝ)^n := one_le_pow₀ (by norm_num)
    have h := hstep (4^n*t) (by nlinarith)
    rw [pow_succ', mul_assoc]
    unfold sectionFactor at h
    split_ifs at h ih ⊢ with he
    · have heq : A * Real.sqrt (4*(4^n*t)/s) * (t/(4^n*t)) =
          2 / 2^n * A * Real.sqrt (t/s) := by
        rw [show 4*(4^n*t)/s = (2*2^n)^2 * (t/s) by
          rw [mul_pow, ← pow_mul, mul_comm n, pow_mul]
          ring, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
        rw [show (4:ℝ)^n = (2^n)^2 by rw [← pow_mul, mul_comm n, pow_mul]; norm_num]
        field_simp
      rw [heq] at h
      rw [pow_succ, show (4:ℝ)/(2^n*2) = 2/2^n by ring]
      rw [show (4:ℝ)/2^n = 2*(2/2^n) by ring] at ih
      linarith
    · have heq : A * (4*(4^n*t)/s) * (t/(4^n*t)) = 4*A*(t/s) := by field_simp
      rw [heq] at h
      push_cast
      linarith


def angularConst (d : ℕ) := 32 * overlapConst d

theorem angularConst_pos (d : ℕ) : 0 < angularConst d :=
  mul_pos (by norm_num) (overlapConst_pos d)

theorem J_trivial (hd : 2 ≤ d) (ht : 0 < t) (ht' : t < 1/32) (ξ : X d) :
    J t ξ ≤ angularConst d * t := by
  refine (J_le_volume ht ht' ξ).trans ((band_volume hd ht ht').trans ?_)
  apply mul_le_mul_of_nonneg_right _ ht.le
  unfold angularConst
  linarith [overlapConst_ge d, overlapConst_pos d]

/-- Lemma 2.3, all nonzero shifts up to four. -/
theorem J_near (hd : 2 ≤ d) (ht : 0 < t) (ht' : t < 1/32)
    {ξ : X d} (hx : 0 < ‖ξ‖) (hx' : ‖ξ‖ ≤ 4) :
    J t ξ ≤ angularConst d * t * min 1
      (if d = 2 then Real.sqrt (t/‖ξ‖) else (t/‖ξ‖)*ell t) := by
  rw [mul_min_of_nonneg _ _ (mul_pos (angularConst_pos d) ht).le, mul_one]
  apply le_min (J_trivial hd ht ht' ξ)
  obtain ⟨n, hcut, hlog⟩ := scale_count ht ht'
  obtain ⟨h0, hs⟩ := layer_estimates hd ht ht' hx
  have h := sum_layers (d := d) (A := overlapConst d * t) ht hx
    (fun z => ∫ p in tube t ξ z, (weight t (p-ξ))⁻¹) h0 hs n
  have he : tube t ξ (4^n*t) = band d t := by
    refine inter_eq_self_of_subset_left fun p hp => ?_
    change |‖p-ξ‖^2 - 1| ≤ _
    rw [abs_le]
    have hp' : ‖p-ξ‖ ≤ 6 := by linarith [norm_sub_le p ξ, band_norm ht' hp]
    constructor <;> nlinarith [norm_nonneg (p-ξ)]
  rw [he] at h
  refine h.trans ?_
  unfold angularConst
  split
  · have hh : 5 - 4 / 2^n ≤ (32:ℝ) := by
      have : (0:ℝ) ≤ 4 / 2^n := by positivity
      linarith
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh
      (mul_pos (overlapConst_pos d) ht).le) (Real.sqrt_nonneg _)).trans_eq (by ring)
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hlog
    (mul_pos (overlapConst_pos d) ht).le) (div_pos ht hx).le).trans_eq (by ring)

theorem J_near' (hd : 2 ≤ d) (ht : 0 < t) (ht' : t < 1/32)
    {ξ : X d} (hx : 0 < ‖ξ‖) (hx' : ‖ξ‖ ≤ 4) :
    J t ξ ≤ angularConst d * t *
      (if d = 2 then Real.sqrt (t/‖ξ‖) else (t/‖ξ‖)*ell t) :=
  (J_near hd ht ht' hx hx').trans (mul_le_mul_of_nonneg_left
    (min_le_right _ _) (mul_pos (angularConst_pos d) ht).le)

theorem J_large (hd : 2 ≤ d) (ht : 0 < t) (ht' : t < 1/32)
    {ξ : X d} (hx : 4 < ‖ξ‖) :
    J t ξ ≤ angularConst d * t^2 / ‖ξ‖^2 := by
  refine (J_far hd ht ht' hx).trans ?_
  gcongr
  unfold angularConst
  linarith [overlapConst_ge d, overlapConst_pos d]


theorem psi_ge (ht : 0 < t) (ht' : t < 1/32) (d : ℕ) : t ≤ psi d t := by
  unfold psi
  split
  · nlinarith [Real.sq_sqrt ht.le, Real.sqrt_nonneg t]
  exact le_mul_of_one_le_right ht.le (ell_ge ht ht')

theorem chordRate_ge (ht : 0 < t) (ht' : t < 1/32) (d : ℕ) : t ≤ chordRate d t := by
  unfold chordRate
  split
  · nlinarith [Real.sq_sqrt ht.le, Real.sqrt_nonneg t]
  exact le_mul_of_one_le_right ht.le (one_le_pow₀ (ell_ge ht ht'))

/-- Lemma 2.3, the uniform estimate needed for a divergence of an L² field. -/
theorem J_uniform (hd : 2 ≤ d) (ht : 0 < t) (ht' : t < 1/32) (ξ : X d) :
    ‖ξ‖^2 * J t ξ ≤ 8 * angularConst d * t * psi d t := by
  have hA := angularConst_pos d
  have hp := ht.trans_le (psi_ge ht ht' d)
  by_cases hfar : 4 < ‖ξ‖
  · have h := (le_div_iff₀ (sq_pos_of_pos (show 0 < ‖ξ‖ by linarith))).mp
      (J_large hd ht ht' hfar)
    nlinarith [mul_le_mul_of_nonneg_left (psi_ge ht ht' d) (mul_pos hA ht).le,
      mul_pos (mul_pos hA ht) hp]
  have hx' := le_of_not_gt hfar
  rcases (norm_nonneg ξ).eq_or_lt with hz|hx
  · rw [← hz, zero_pow (by decide : 2 ≠ 0), zero_mul]
    positivity
  refine (mul_le_mul_of_nonneg_left (J_near' hd ht ht' hx hx') (sq_nonneg _)).trans ?_
  change _ ≤ 8 * angularConst d * t * (if d = 2 then Real.sqrt t else t * ell t)
  split
  · have hs : ‖ξ‖^2 * Real.sqrt (t/‖ξ‖) ≤ 8*Real.sqrt t := by
      rw [← sq_le_sq₀ (by positivity) (by positivity), mul_pow, mul_pow,
        Real.sq_sqrt (by positivity), Real.sq_sqrt ht.le]
      have h3 := pow_le_pow_left₀ hx.le hx' 3
      field_simp
      norm_num at h3
      nlinarith [mul_le_mul_of_nonneg_right h3 hx.le]
    linarith [mul_le_mul_of_nonneg_left hs (mul_pos hA ht).le]
  have he : ‖ξ‖^2 * (t/‖ξ‖) = ‖ξ‖ * t := by field_simp
  have hlog : 0 < ell t := lt_of_lt_of_le zero_lt_one (ell_ge ht ht')
  linarith [congrArg (fun x => x * angularConst d * t * ell t) he,
    mul_le_mul_of_nonneg_right (show ‖ξ‖ ≤ 8 by linarith)
      (show 0 ≤ angularConst d * t^2 * ell t by positivity)]

end Packing.Shell
