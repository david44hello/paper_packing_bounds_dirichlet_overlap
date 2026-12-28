-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Section 3. Optimizing both costs in the cube estimate.
module
public import Packing.Stability.Statement

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal Asymptotics
namespace Packing.Stability
open Classical
variable {d : ℕ} {F S : Set (X d)} {M : ℝ} {U : X d → ℝ}

def shellFactor (d : ℕ) (b : ℝ) :=
  if d = 2 then (Real.sqrt b)⁻¹ else logFactor b ^ 4

/-- The logarithmic weight of the omitted shell in dimensions at least three. -/
theorem shell_log {t x : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) (hx : 0 < x)
    (hl : 1 ≤ Real.log x) :
    logFactor (t / logFactor t ^ 4 / x) ≤ 6 * Real.log x * logFactor t := by
  have ht' := ht.1
  have h := logFactor_ge ht
  have hd := zero_lt_one.trans_le h
  rw [logFactor_eq (by positivity), Real.log_div (by positivity) hx.ne',
    Real.log_div ht'.ne' (by positivity), Real.log_pow]
  push_cast
  nlinarith [logFactor_eq ht', Real.log_le_sub_one_of_pos hd,
    mul_le_mul_of_nonneg_right hl hd.le,
    mul_le_mul_of_nonneg_left h (zero_le_one.trans hl)]

/-- Fix the large denominator before seeing the potential, enclosing cube or loss. -/
theorem large_denominator {a A k r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    ∃ x : ℝ, 8 < x ∧ 1 ≤ Real.log x ∧ k / x < r ∧
      A * (k / Real.sqrt x) ≤ a / 4 ∧
      A * (k / x * (6 * Real.log x) ^ 4) ≤ a / 4 := by
  have hlog : Tendsto (fun x : ℝ => Real.log x ^ 4 / x) atTop (𝓝 0) :=
    (Real.isLittleO_pow_log_id_atTop (n := 4)).tendsto_div_nhds_zero
  have hp : 0 < a / 4 := by positivity
  have hlim : Tendsto (fun x : ℝ => A * (k / x * (6 * Real.log x) ^ 4)) atTop (𝓝 0) := by
    convert (hlog.const_mul (A * k * 6 ^ 4)) using 1
    · ext x
      ring
    · simp
  have hs : Tendsto (fun x : ℝ => A * (k / Real.sqrt x)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := k) |>.div_atTop Real.tendsto_sqrt_atTop).const_mul A
  have hr' : Tendsto (fun x : ℝ => k / x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  exact ((eventually_gt_atTop (8 : ℝ)).and
    ((Real.tendsto_log_atTop.eventually_ge_atTop 1).and
      ((hr'.eventually (gt_mem_nhds hr)).and
        ((hs.eventually (ge_mem_nhds hp)).and (hlim.eventually (ge_mem_nhds hp)))))).exists

theorem shell_absorption {a A k x t : ℝ} (d : ℕ) (hA : 0 < A) (hk : 0 < k) (hx : 0 < x)
    (hl : 1 ≤ Real.log x) (ht : t ∈ Ioc (0 : ℝ) 1)
    (hs : A * (k / Real.sqrt x) ≤ a / 4)
    (hh : A * (k / x * (6 * Real.log x) ^ 4) ≤ a / 4) :
    A * (k / x * rate d t * shellFactor d (heatGain d t / x)) ≤ a / 4 := by
  have ht' := ht.1
  unfold rate shellFactor heatGain
  split
  · rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq ht'.le]
    convert hs using 1
    have hx' := Real.sqrt_pos.mpr hx
    field_simp
    nlinarith [Real.sq_sqrt hx.le]
  · have hd := logFactor_ge ht
    have hd' := zero_lt_one.trans_le hd
    change A * (k / x * (logFactor t ^ 4)⁻¹ *
      logFactor (t / logFactor t ^ 4 / x) ^ 4) ≤ _
    have hb : t / logFactor t ^ 4 / x ∈ Ioc (0 : ℝ) 1 := by
      have hx1 : 1 ≤ x := by
        linarith [Real.log_le_sub_one_of_pos hx]
      refine ⟨by positivity, (div_le_self (by positivity) hx1).trans ?_⟩
      exact (div_le_self ht'.le (one_le_pow₀ hd)).trans ht.2
    refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (zero_le_one.trans (logFactor_ge hb))
        (shell_log ht hx hl) 4) (by positivity)) hA.le) ?_
    rw [mul_pow]
    convert hh using 1
    field_simp

/-- Both error terms in §3.5 are at most one quarter of the original saving.
The zero endpoint follows by sending the omitted width to zero. -/
theorem optimize (d : ℕ) {a A r : ℝ} (ha : 0 < a) (hA : 0 < A) (hr : 0 < r) :
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, t ∈ Icc (0 : ℝ) 1 → ∀ y : ℝ,
      (∀ l b : ℝ, l ∈ Ioo (0 : ℝ) r → b ∈ Ioo (0 : ℝ) (1/8) →
        y ≤ -a * l * t + A * b + A * l ^ 2 * t * shellFactor d b) →
      y ≤ -c * heatGain d t := by
  let k := 4 * A / a
  have hk : 0 < k := by unfold k; positivity
  obtain ⟨x,hx,hl,hk',hs,hh⟩ := large_denominator (A := A) (k := k) ha hr
  have hx' : 0 < x := by linarith
  refine ⟨a * (k / x) / 2, by positivity, ?_⟩
  intro t ht y h
  rcases ht.1.eq_or_lt with hz|hp
  · subst t
    rw [gain_eq, zero_mul, mul_zero]
    refine le_of_forall_pos_le_add fun ε hε => ?_
    let b := min (ε / A) (1/16)
    have hb : b ∈ Ioo (0 : ℝ) (1/8) :=
      ⟨by unfold b; positivity, (min_le_right _ _).trans_lt (by norm_num)⟩
    have hab : A * b ≤ ε := (le_div_iff₀' hA).mp (min_le_left _ _)
    linarith [h (r/2) b ⟨by positivity, by linarith⟩ hb]
  have ht' : t ∈ Ioc (0 : ℝ) 1 := ⟨hp, ht.2⟩
  let l := k / x * rate d t
  let b := heatGain d t / x
  have hpos := rate_pos d ht'
  have hℓ : l ∈ Ioo (0 : ℝ) r :=
    ⟨by unfold l; positivity,
      (mul_le_of_le_one_right (by positivity) (rate_le d ht')).trans_lt hk'⟩
  have hb : b ∈ Ioo (0 : ℝ) (1/8) := by
    refine ⟨div_pos (by rw [gain_eq]; positivity) hx', (div_lt_iff₀ hx').mpr ?_⟩
    linarith [gain_le d ht, ht.2]
  have h1 : A * b = a / 4 * (l * t) := by
    unfold b l k
    rw [gain_eq]
    field_simp
  have h2 : A * (l * shellFactor d b) ≤ a / 4 :=
    shell_absorption d hA hk hx' hl ht' hs hh
  have h3 : l * t = k / x * heatGain d t := by unfold l; rw [gain_eq]; ring
  have h4 := mul_le_mul_of_nonneg_right h2 (mul_nonneg hℓ.1.le hp.le)
  linarith only [h l b hℓ hb, h1, h4, congrArg (fun w => a * w) h3]

/-- Pre-optimization inequality per unit volume, with two independent small parameters. -/
def TrialEstimate (d : ℕ) (a A r C M : ℝ) : Prop :=
  ∀ {F S : Set (X d)}, Enclosed F S → IsCube S →
    ∀ {U : X d → ℝ}, Potential F U M →
    ∀ l b : ℝ, l ∈ Ioo (0 : ℝ) r → b ∈ Ioo (0 : ℝ) (1/8) →
    potentialCount F 1 U / vol S ≤ L d - a * l * z F S + A * b +
      A * l ^ 2 * z F S * shellFactor d b + C * ((∫ x in F, U x) / vol S)

def CubeBound (d : ℕ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ M : ℝ, 0 < M → ∃ C : ℝ, 0 < C ∧ CubeEstimate d c C M

theorem cube_of_trials {a A r : ℝ} (ha : 0 < a) (hA : 0 < A) (hr : 0 < r)
    (ht : ∀ M : ℝ, 0 < M → ∃ C : ℝ, 0 < C ∧ TrialEstimate d a A r C M) :
    CubeBound d := by
  obtain ⟨c,hc,h⟩ := optimize d ha hA hr
  refine ⟨c,hc,?_⟩
  intro M hM
  obtain ⟨C,hC,hu⟩ := ht M hM
  refine ⟨C,hC,?_⟩
  intro F S hfs hs U hU
  have hv := h _ hfs.z_mem
    (potentialCount F 1 U / vol S - L d - C * ((∫ x in F, U x) / vol S))
    (fun l b hl hb => by linarith only [hu hfs hs hU l b hl hb])
  have hdiv : potentialCount F 1 U / vol S ≤
      L d - c * heatGain d (z F S) + C * ((∫ x in F, U x) / vol S) := by linarith
  rw [div_le_iff₀ hfs.positive, add_mul, mul_assoc C, div_mul_cancel₀ _ hfs.positive.ne'] at hdiv
  linarith

end Packing.Stability
