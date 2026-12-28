-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - The Fourier shell estimates for nested domains in Section 2.
module
public import Packing.Shell.Angular

@[expose] public noncomputable section
open MeasureTheory Set Module
open scoped InnerProductSpace
namespace Packing.Shell
variable {d : ℕ} {t : ℝ}

open Metric Filter

/-- The ball growth condition on the square modulus of the multiplier. -/
def BallGrowth (B : ℝ) (f : X d → ℝ) : Prop :=
  ∀ s : ℝ, 0 < s → IntegrableOn f (closedBall 0 s) ∧ (∫ ξ in closedBall 0 s, f ξ) ≤ B * s

def partialMass (t : ℝ) (f : X d → ℝ) (s : ℝ) :=
  ∫ ξ in closedBall 0 s, f ξ * J t ξ

variable {B : ℝ} {f : X d → ℝ}

theorem partial_integrable (hd : 2 ≤ d) (ht : 0 < t) (ht' : t < 1/32)
    (hg : BallGrowth B f) {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun ξ => f ξ * J t ξ) (closedBall 0 r) :=
  (hg r hr).1.mul_bdd (J_measurable ht).aestronglyMeasurable
    (c := angularConst d * t) (Eventually.of_forall fun ξ => by
      rw [Real.norm_of_nonneg (J_nonneg ht _)]
      exact J_trivial hd ht ht' ξ)

private theorem grow {r : ℝ} (hr : 0 < r) (hd : 2 ≤ d) (ht : 0 < t) (ht' : t < 1/32)
    (hf : ∀ ξ, 0 ≤ f ξ) (hg : BallGrowth B f) {M : ℝ} (hM : 0 ≤ M)
    (hJ : ∀ ξ : X d, r < ‖ξ‖ → J t ξ ≤ M) :
    partialMass t f (4*r) - partialMass t f r ≤ B * (4*r) * M := by
  have hr' : 0 < 4*r := by positivity
  have hi := partial_integrable hd ht ht' hg hr'
  have hsub : closedBall (0 : X d) r ⊆ closedBall 0 (4*r) := closedBall_subset_closedBall (by linarith)
  let s := closedBall (0 : X d) (4*r) \ closedBall 0 r
  have hfi : IntegrableOn f s := (hg _ hr').1.mono_set sdiff_subset
  unfold partialMass
  rw [← setIntegral_sdiff measurableSet_closedBall hi hsub]
  have h := setIntegral_mono_on (hi.mono_set (show s ⊆ _ from sdiff_subset))
    (hfi.mul_const M) (measurableSet_closedBall.diff measurableSet_closedBall)
    (fun ξ hξ => mul_le_mul_of_nonneg_left (hJ ξ (by
      simpa [mem_closedBall] using hξ.2)) (hf ξ))
  rw [integral_mul_const] at h
  have hh := setIntegral_mono_set (hg _ hr').1 (Eventually.of_forall hf)
    (show s ≤ᵐ[volume] closedBall 0 (4*r) from Eventually.of_forall fun _ h => h.1)
  exact h.trans (mul_le_mul_of_nonneg_right (hh.trans (hg _ hr').2) hM)

private theorem J_decreasing_majorant (hd : 2 ≤ d) (ht : 0 < t) (ht' : t < 1/32)
    {r : ℝ} (hr : 0 < r) (ξ : X d) (hx : r < ‖ξ‖) :
    J t ξ ≤ angularConst d * t *
      (if d = 2 then Real.sqrt (t/r) else (t/r)*ell t) := by
  have hA := angularConst_pos d
  have hl : 0 < ell t := zero_lt_one.trans_le (ell_ge ht ht')
  have hp := hr.trans hx
  have hh : t/‖ξ‖ ≤ t/r := by gcongr
  rcases le_or_gt ‖ξ‖ 4 with h|h
  · refine (J_near' hd ht ht' hp h).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    split
    · exact Real.sqrt_le_sqrt hh
    exact mul_le_mul_of_nonneg_right hh hl.le
  have he : t/‖ξ‖ ≤ 1 := (div_le_one hp).mpr (by linarith)
  have ht0 := div_pos ht hp
  have hq : t/‖ξ‖^2 ≤ t/‖ξ‖ := by
    exact div_le_div_of_nonneg_left ht.le hp (by nlinarith)
  refine (J_large hd ht ht' h).trans ?_
  rw [show angularConst d * t^2 / ‖ξ‖^2 = angularConst d * t * (t/‖ξ‖^2) by ring]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply hq.trans
  split
  · exact (Real.le_sqrt ht0.le (by positivity)).mpr (by nlinarith)
  exact hh.trans (le_mul_of_one_le_right (by positivity) (ell_ge ht ht'))

theorem partial_near (hd : 2 ≤ d) (ht : 0 < t) (ht' : t < 1/32)
    (hf : ∀ ξ, 0 ≤ f ξ) (hg : BallGrowth B f) (hB : 0 ≤ B) (n : ℕ) :
    partialMass t f (4^n*t) ≤ angularConst d * B * t^2 *
      (if d = 2 then 4*2^n else (4*n+1:ℝ)*ell t) := by
  have hA := angularConst_pos d
  have hl : 0 < ell t := zero_lt_one.trans_le (ell_ge ht ht')
  induction n with
  | zero =>
    have h := integral_mono (partial_integrable hd ht ht' hg ht)
      ((hg _ ht).1.mul_const (angularConst d * t))
      (fun ξ => mul_le_mul_of_nonneg_left (J_trivial hd ht ht' ξ) (hf ξ))
    rw [integral_mul_const] at h
    rw [pow_zero, one_mul]
    apply h.trans
    refine (mul_le_mul_of_nonneg_right (hg t ht).2 (by positivity)).trans ?_
    rw [show B * t * (angularConst d * t) = angularConst d * B * t^2 by ring]
    exact le_mul_of_one_le_right (by positivity) (by
      split
      · norm_num
      simpa using ell_ge ht ht')
  | succ n ih =>
    have hr : 0 < 4^n*t := by positivity
    have h := grow hr hd ht ht' hf hg (hJ := J_decreasing_majorant hd ht ht' hr)
      (by split <;> positivity)
    rw [pow_succ', mul_assoc]
    apply le_trans (sub_le_iff_le_add.mp h)
    split_ifs at * with he
    · have hs : Real.sqrt (t / (4^n*t)) = (2^n:ℝ)⁻¹ := by
        rw [show t / (4^n*t) = ((2:ℝ)^n)⁻¹ ^ 2 by
          rw [show (4:ℝ)^n = (2^n)^2 by rw [← pow_mul, mul_comm n, pow_mul]; norm_num]
          field_simp, Real.sqrt_sq (by positivity)]
      rw [hs, pow_succ]
      apply (add_le_add le_rfl ih).trans_eq
      rw [show (4:ℝ)^n = (2^n)^2 by rw [← pow_mul, mul_comm n, pow_mul]; norm_num]
      field_simp
      ring
    apply (add_le_add le_rfl ih).trans_eq
    push_cast
    field_simp
    ring


private theorem partial_far (hd : 2 ≤ d) (ht : 0 < t) (ht' : t < 1/32)
    (hf : ∀ ξ, 0 ≤ f ξ) (hg : BallGrowth B f) (hB : 0 ≤ B)
    {R : ℝ} (hr : 4 ≤ R) (n : ℕ) :
    partialMass t f (4^n*R) ≤ partialMass t f R +
      angularConst d * B * t^2 * (2 - 2 / 4^n) := by
  have hA := angularConst_pos d
  have hR : 0 < R := by linarith
  induction n with
  | zero => norm_num
  | succ n ih =>
    have hr' : 4 ≤ 4^n * R := hr.trans (le_mul_of_one_le_left hR.le (one_le_pow₀ (by norm_num)))
    have hp : 0 < 4^n*R := by positivity
    have hx (ξ : X d) (h : 4^n*R < ‖ξ‖) :
        J t ξ ≤ angularConst d * t^2 / (4^n*R)^2 :=
      (J_large hd ht ht' (hr'.trans_lt h)).trans (by gcongr)
    have h := grow hp hd ht ht' hf hg (hJ := hx) (by positivity)
    have hcost : B * (4*(4^n*R)) * (angularConst d * t^2 / (4^n*R)^2) ≤
        angularConst d * B * t^2 * (1 / 4^n) := by
      field_simp
      nlinarith [mul_le_mul_of_nonneg_left hr hB]
    rw [pow_succ', mul_assoc]
    have hp' : 0 ≤ angularConst d * B * t^2 * (1/4^n) := by positivity
    rw [show (2:ℝ)/(4*4^n) = (1/4^n)/2 by ring]
    rw [show (2:ℝ)/4^n = 2*(1/4^n) by ring] at ih
    linarith

private theorem near_cutoff (hd : 2 ≤ d) (ht : 0 < t) (ht' : t < 1/32)
    (hf : ∀ ξ, 0 ≤ f ξ) (hg : BallGrowth B f) (hB : 0 ≤ B) :
    ∃ R ≥ 4, partialMass t f R ≤ 64 * angularConst d * B * t * chordRate d t := by
  have hA := angularConst_pos d
  obtain ⟨m, hm, hl⟩ := scale_count ht ht'
  let hit : ℕ → Prop := fun n => 64 ≤ 4^n*t
  have hex : ∃ n, hit n := ⟨m,hm⟩
  let n := Nat.find hex
  have hn : 64 ≤ 4^n*t := Nat.find_spec hex
  have hnm : n ≤ m := Nat.find_min' hex hm
  have hub : 4^n*t ≤ 256 := by
    have hn0 : n ≠ 0 := by intro hz; rw [hz, pow_zero, one_mul] at hn; linarith
    have hprev : ¬ 64 ≤ 4^(n-1)*t := Nat.find_min hex (show n-1 < n by omega)
    rw [show (4:ℝ)^n = 4*4^(n-1) by rw [← pow_succ', Nat.sub_add_cancel (by omega)]]
    linarith
  refine ⟨4^n*t, by linarith, (partial_near hd ht ht' hf hg hB n).trans ?_⟩
  change _ ≤ 64 * angularConst d * B * t *
    (if d = 2 then Real.sqrt t else t * ell t ^ 2)
  split
  · have hh : (2:ℝ)^n * Real.sqrt t ≤ 16 := by
      rw [← sq_le_sq₀ (by positivity) (by norm_num), mul_pow, Real.sq_sqrt ht.le,
        ← pow_mul, mul_comm n, pow_mul]
      norm_num
      exact hub
    have he : 2^n*t ≤ 16*Real.sqrt t := by
      nlinarith [mul_le_mul_of_nonneg_right hh (Real.sqrt_nonneg t),
        congrArg (fun x => 2^n*x) (Real.sq_sqrt ht.le)]
    linarith [mul_le_mul_of_nonneg_left he (show 0 ≤ angularConst d * B * t by positivity)]
  have hh : 4*(n:ℝ)+1 ≤ 64*ell t := by
    linarith [Nat.cast_le (α := ℝ) |>.mpr hnm, ell_ge ht ht']
  have hp : 0 < ell t := zero_lt_one.trans_le (ell_ge ht ht')
  linarith [mul_le_mul_of_nonneg_left hh (show 0 ≤ angularConst d * B * t^2 * ell t by positivity)]

/-- Chord kernel summation after (4.3). This includes integrability, by
exhaustion and a uniform bound on the tail sums. -/
theorem integrate_growth (hd : 2 ≤ d) (ht : 0 < t) (ht' : t < 1/32)
    (hf : ∀ ξ, 0 ≤ f ξ) (hg : BallGrowth B f) (hB : 0 ≤ B) :
    Integrable (fun ξ => f ξ * J t ξ) ∧
    (∫ ξ, f ξ * J t ξ) ≤ 66 * angularConst d * B * t * chordRate d t := by
  obtain ⟨R,hR,hcut⟩ := near_cutoff hd ht ht' hf hg hB
  have hR' : 0 < R := by linarith
  have hA := angularConst_pos d
  have hc := aecover_closedBall (μ := volume) (x := (0:X d))
    (show Tendsto (fun n : ℕ => 4^n*R) atTop atTop from
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 4)).atTop_mul_const hR')
  have hb : ∀ᶠ n : ℕ in atTop, partialMass t f (4^n*R) ≤
      66 * angularConst d * B * t * chordRate d t := by
    refine Eventually.of_forall fun n => ?_
    have hh := partial_far hd ht ht' hf hg hB hR n
    linarith [mul_le_mul_of_nonneg_left (chordRate_ge ht ht' d)
      (show 0 ≤ angularConst d * B * t by positivity),
      show 0 ≤ angularConst d * B * t^2 * (2/4^n) by positivity]
  have hi : Integrable (fun ξ => f ξ * J t ξ) :=
    hc.integrable_of_integral_bounded_of_nonneg_ae _
      (fun n => partial_integrable hd ht ht' hg (by positivity))
      (Eventually.of_forall fun ξ => mul_nonneg (hf ξ) (J_nonneg ht ξ)) hb
  exact ⟨hi, le_of_tendsto (hc.integral_tendsto_of_countably_generated hi) hb⟩

end Packing.Shell
