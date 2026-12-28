-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - From pointwise lattice angular estimates and ball growth to the full chord trace.
module
public import Packing.Core
public import Packing.Filler.Annuli
public import Packing.Filler.Torus

@[expose] public noncomputable section
open MeasureTheory Set
namespace Packing.Filler

variable {d : ℕ} {R B M γ t : ℝ} {E : Finset (Lattice d)}
def profile (d : ℕ) (B t : ℝ) :=
  if d = 2 then B * t else B * t * Real.log (Real.exp 1 / t)

/-- Pointwise periodic version of the §2 angular estimates with the shell
widened to 64 t / γ². In the outer region the bound on r² J also controls
the infinite chord tail. -/
structure Pointwise (B R t : ℝ) (E : Finset (Lattice d)) : Prop where
  sup : ∀ l : Lattice d, ‖frequency R l‖ ^ 2 * angularSum R t E l ≤
    B * t * psi d t * R ^ d
  trivial : ∀ l, angularSum R t E l ≤ profile d B t * R ^ d
  decay : ∀ r, t ≤ r → ∀ l, r < ‖frequency R l‖ →
    angularSum R t E l ≤ profile d B t *
      (if d = 2 then Real.sqrt (t / r) else t / r) * R ^ d

def Section2Angular (d : ℕ) : Prop :=
  ∀ γ : ℝ, 0 < γ → γ < 1 / 4 → ∃ B : ℝ, 0 < B ∧
    ∀ t : ℝ, 0 < t → t < 1 / 32 → ∃ R₀ : ℝ, ∀ R : ℝ, R₀ ≤ R → 0 < R →
      ∀ E : Finset (Lattice d), Wide R γ t E → Pointwise B R t E

private theorem log_est (ht : 0 < t) (ht' : t < 1 / 32) :
    1 ≤ Real.log (2 / t) ∧ Real.log (2 / t) ≤ Real.log (Real.exp 1 / t) := by
  constructor
  · rw [Real.le_log_iff_exp_le (by positivity)]
    exact Real.exp_one_lt_three.le.trans ((le_div_iff₀ ht).mpr (by linarith))
  · exact Real.log_le_log (by positivity) (div_le_div_of_nonneg_right
      (by linarith [Real.add_one_le_exp 1]) ht.le)

private theorem scale_profile (d : ℕ) (hB : 0 < B) (hM : 0 ≤ M) (ht : 0 < t)
    (ht' : t < 1 / 32) (n : ℕ) (hn : (4 : ℝ) ^ n * t ≤ 16)
    (hl : 4 * (n : ℝ) + 1 ≤ 16 * Real.log (2 / t)) :
    profile d B t * M * t * (if decide (d = 2) then 4 * (2 : ℝ) ^ n else 4 * (n : ℝ) + 1) ≤
      16 * B * t * chordRate d t * M := by
  simp only [profile, chordRate, decide_eq_true_eq]
  split
  · have hh : (2 : ℝ) ^ n * Real.sqrt t ≤ 4 := by
      rw [← sq_le_sq₀ (by positivity) (by norm_num), mul_pow, Real.sq_sqrt ht.le,
        ← pow_mul, mul_comm n, pow_mul]
      norm_num
      exact hn
    have he : 2 ^ n * t ≤ 4 * Real.sqrt t := by
      have he' := mul_le_mul_of_nonneg_right hh (Real.sqrt_nonneg t)
      rw [mul_assoc, ← sq, Real.sq_sqrt ht.le] at he'
      exact he'
    linarith only [mul_le_mul_of_nonneg_left he (show 0 ≤ B * t * M by positivity)]
  · obtain ⟨h1,h2⟩ := log_est ht ht'
    have hp : 0 < Real.log (Real.exp 1 / t) := by linarith
    have he : 4 * (n : ℝ) + 1 ≤ 16 * Real.log (Real.exp 1 / t) := by linarith
    linarith only [mul_le_mul_of_nonneg_left he
      (show 0 ≤ B * t ^ 2 * M * Real.log (Real.exp 1 / t) by positivity)]

theorem Pointwise.chord (h : Pointwise B R t E) (hB : 0 < B) (hR : 0 < R)
    (ht : 0 < t) (ht' : t < 1 / 32) (K₀ : Lattice d → ℂ)
    (hM : 0 ≤ M) (hg : ChordGrowth R K₀ M) :
    WeightedSum R t E K₀ (17 * B * t * chordRate d t * M) := by
  classical
  let w := fun l => R ^ d * ‖K₀ l‖ ^ 2
  let v := fun l => ‖K₀ l‖ ^ 2 * angularSum R t E l
  let x := fun l : Lattice d => ‖frequency R l‖
  have hw : Growth x w t M := by
    intro r hr s hs
    unfold w
    rw [← Finset.mul_sum]
    exact hg r (ht.trans_le hr) s hs
  have hv0 (i) : v i ≤ profile d B t * w i := by
    unfold v w
    rw [← mul_assoc, mul_comm (‖K₀ i‖ ^ 2)]
    exact mul_le_mul_of_nonneg_right (h.trivial i) (sq_nonneg _)
  have hv1 (r) (hr : t ≤ r) (i) (hi : r < x i) :
      v i ≤ profile d B t * (if decide (d = 2) then Real.sqrt (t / r) else t / r) * w i := by
    unfold v w
    rw [← mul_assoc, mul_comm (‖K₀ i‖ ^ 2)]
    simp only [decide_eq_true_eq]
    exact mul_le_mul_of_nonneg_right (h.decay r hr i hi) (sq_nonneg _)
  have hv2 (i) (hi : t ≤ x i) :
      v i ≤ B * t * psi d t / x i ^ 2 * w i := by
    have hx := ht.trans_le hi
    have hs := h.sup i
    change x i ^ 2 * angularSum R t E i ≤ _ at hs
    unfold v w
    have he : angularSum R t E i ≤ B * t * psi d t / x i ^ 2 * R ^ d := by
      rw [div_mul_eq_mul_div, le_div_iff₀' (by positivity)]
      exact hs
    rw [← mul_assoc, mul_comm (‖K₀ i‖ ^ 2)]
    exact mul_le_mul_of_nonneg_right he (sq_nonneg _)
  obtain ⟨n,hlo,hhi,hlog⟩ := scales ht ht'
  obtain ⟨h1,h2⟩ := log_est ht ht'
  have hψ := (rates_nonneg d ht ht').1
  have hle : psi d t ≤ chordRate d t := by
    unfold psi chordRate
    split
    · exact le_rfl
    · exact mul_le_mul_of_nonneg_left (by nlinarith) ht.le
  have hp : 0 ≤ profile d B t := by
    have : 0 < Real.log (Real.exp 1 / t) := by linarith
    unfold profile
    split <;> positivity
  intro s
  change (∑ i ∈ s, v i) ≤ _
  rw [← Finset.sum_filter_add_sum_filter_not s (fun i => x i ≤ 4 ^ n * t)]
  have hnear := (annuli (decide (d = 2)) ht hp hM hw hv0 hv1 n
    (s.filter fun i => x i ≤ 4 ^ n * t) (fun i hi => (Finset.mem_filter.mp hi).2)).trans
      (scale_profile d hB hM ht ht' n hhi hlog)
  have hfar := far_sum ht (by positivity) hM hw hv2 (fun i => by unfold w; positivity)
    (s.filter fun i => ¬ x i ≤ 4 ^ n * t) (r := 4) (by linarith)
    (fun i hi => hlo.trans (le_of_not_ge (Finset.mem_filter.mp hi).2))
  linarith only [hnear, hfar, mul_le_mul_of_nonneg_left hle
    (show 0 ≤ B * t * M by positivity)]

theorem periodic_angular (h : Section2Angular d) : PeriodicAngular d := by
  intro γ hg hg'
  obtain ⟨B, hB, hh⟩ := h γ hg hg'
  refine ⟨17 * B, by positivity, ?_⟩
  intro t ht ht'
  obtain ⟨R₀, hr⟩ := hh t ht ht'
  refine ⟨R₀, ?_⟩
  intro R hr' hR E hE
  have ha := hr R hr' hR E hE
  refine ⟨fun l => (ha.sup l).trans ?_, fun K _ => ha.chord hB hR ht ht' K⟩
  have hψ := (rates_nonneg d ht ht').1
  gcongr
  linarith

end Packing.Filler
