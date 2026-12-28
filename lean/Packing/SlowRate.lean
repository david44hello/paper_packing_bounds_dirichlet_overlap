-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Packing.Core

@[expose] public noncomputable section
open MeasureTheory Filter Topology
namespace Packing

private lemma slow_aux_inner_log_one_le {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) :
    1 ≤ Real.log (100 / t) := by
  have hlog10 : (1 / 2 : ℝ) ≤ Real.log 10 := by
    have h := Real.log_le_sub_one_of_pos
      (by norm_num : (0 : ℝ) < (10 : ℝ)⁻¹)
    rw [Real.log_inv] at h
    norm_num at h
    linarith
  have hlog100 : (1 : ℝ) ≤ Real.log 100 := by
    calc
      (1 : ℝ) ≤ Real.log 10 + Real.log 10 := by linarith
      _ = Real.log ((10 : ℝ) * 10) :=
        (Real.log_mul (by norm_num : (10 : ℝ) ≠ 0)
          (by norm_num : (10 : ℝ) ≠ 0)).symm
      _ = Real.log (100 : ℝ) := by norm_num
  have h100t : (100 : ℝ) ≤ 100 / t := by
    apply (le_div_iff₀ ht).2
    nlinarith
  exact hlog100.trans (Real.log_le_log (by norm_num) h100t)

private lemma slow_aux_exponent_nonneg (d : ℕ) (hd : 2 ≤ d) :
    0 ≤ 1 - 1 / (d : ℝ) := by
  have hdR : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hdpos : 0 < (d : ℝ) := by linarith
  have hdiv : (1 : ℝ) / (d : ℝ) ≤ 1 :=
    (div_le_one hdpos).2 (by linarith)
  linarith

private lemma slow_aux_base_ge_one {l : ℝ} (hl : 0 ≤ l) :
    1 ≤ 1 + l / Real.log (2 + l) := by
  have hlog : 0 < Real.log (2 + l) := Real.log_pos (by linarith)
  exact le_add_of_nonneg_right (div_nonneg hl hlog.le)

private lemma slow_aux_log_scale {c t : ℝ}
    (hc : 0 < c) (hc' : c ≤ 1) (ht : 0 < t) (ht' : t ≤ 1) :
    Real.log (Real.log (100 / t)) ≤ Real.log (Real.log (100 / (c * t))) ∧
      Real.log (Real.log (100 / (c * t))) ≤
        Real.log (Real.log (100 / t)) + Real.log (1 + Real.log (1 / c)) := by
  have ha : 1 ≤ Real.log (100 / t) := slow_aux_inner_log_one_le ht ht'
  have hb : 0 ≤ Real.log (1 / c) := by
    apply Real.log_nonneg
    apply (le_div_iff₀ hc).2
    simpa using hc'
  have ha0 : 0 < Real.log (100 / t) := by linarith
  have hb0 : 0 < 1 + Real.log (1 / c) := by linarith
  have hab :
      Real.log (100 / t) + Real.log (1 / c) ≤
        Real.log (100 / t) * (1 + Real.log (1 / c)) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ha) hb]
  have hident :
      Real.log (100 / (c * t)) =
        Real.log (100 / t) + Real.log (1 / c) := by
    calc
      Real.log (100 / (c * t)) = Real.log ((100 / t) * (1 / c)) := by
        congr 1
        field_simp [ne_of_gt hc, ne_of_gt ht]
      _ = _ := Real.log_mul
        (by positivity : (100 : ℝ) / t ≠ 0)
        (by positivity : (1 : ℝ) / c ≠ 0)
  rw [hident]
  constructor
  · exact Real.log_le_log ha0 (le_add_of_nonneg_right hb)
  · calc
      Real.log (Real.log (100 / t) + Real.log (1 / c)) ≤
          Real.log (Real.log (100 / t) * (1 + Real.log (1 / c))) :=
        Real.log_le_log (by linarith) hab
      _ = Real.log (Real.log (100 / t)) + Real.log (1 + Real.log (1 / c)) :=
        Real.log_mul (ne_of_gt ha0) (ne_of_gt hb0)

private lemma slow_aux_base_scale {l l' A : ℝ}
    (hl : 0 ≤ l) (hll' : l ≤ l') (hA : 0 ≤ A) (hl' : l' ≤ l + A) :
    1 + l' / Real.log (2 + l') ≤
      (1 + A / Real.log 2) * (1 + l / Real.log (2 + l)) := by
  have hl'0 : 0 ≤ l' := hl.trans hll'
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog : 0 < Real.log (2 + l) := Real.log_pos (by linarith)
  have hlog' : 0 < Real.log (2 + l') := Real.log_pos (by linarith)
  have hlog2le : Real.log 2 ≤ Real.log (2 + l) :=
    Real.log_le_log (by norm_num) (by linarith)
  have hlogle : Real.log (2 + l) ≤ Real.log (2 + l') :=
    Real.log_le_log (by linarith) (by linarith)
  have hfrac : l' / Real.log (2 + l') ≤ (l + A) / Real.log (2 + l) := by
    calc
      l' / Real.log (2 + l') ≤ l' / Real.log (2 + l) :=
        (div_le_div_iff₀ hlog' hlog).2
          (mul_le_mul_of_nonneg_left hlogle hl'0)
      _ ≤ (l + A) / Real.log (2 + l) :=
        div_le_div_of_nonneg_right hl' hlog.le
  have hfracA : A / Real.log (2 + l) ≤ A / Real.log 2 :=
    (div_le_div_iff₀ hlog hlog2).2
      (mul_le_mul_of_nonneg_left hlog2le hA)
  have hcross :
      0 ≤ (A / Real.log 2) * (l / Real.log (2 + l)) :=
    mul_nonneg (div_nonneg hA hlog2.le) (div_nonneg hl hlog.le)
  calc
    1 + l' / Real.log (2 + l') ≤ 1 + (l + A) / Real.log (2 + l) := by
      linarith only [hfrac]
    _ = (1 + l / Real.log (2 + l)) + A / Real.log (2 + l) := by
      rw [add_div]
      ring
    _ ≤ (1 + l / Real.log (2 + l)) + A / Real.log 2 := by
      linarith only [hfracA]
    _ ≤ ((1 + l / Real.log (2 + l)) + A / Real.log 2) +
        (A / Real.log 2) * (l / Real.log (2 + l)) :=
      le_add_of_nonneg_right hcross
    _ = (1 + A / Real.log 2) * (1 + l / Real.log (2 + l)) := by ring

theorem slow_ge_one (d : ℕ) (hd : 2 ≤ d) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) : 1 ≤ slow d t := by
  unfold slow
  exact Real.one_le_rpow
    (slow_aux_base_ge_one (Real.log_nonneg (slow_aux_inner_log_one_le ht ht')))
    (slow_aux_exponent_nonneg d hd)

theorem slow_scale (d : ℕ) (hd : 2 ≤ d) {c : ℝ} (hc : 0 < c) (hc' : c ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 → slow d (c*t) ≤ C * slow d t := by
  let A : ℝ := Real.log (1 + Real.log (1 / c))
  let K : ℝ := 1 + A / Real.log 2
  let p : ℝ := 1 - 1 / (d : ℝ)
  have hb : 0 ≤ Real.log (1 / c) := by
    apply Real.log_nonneg
    apply (le_div_iff₀ hc).2
    simpa using hc'
  have hA : 0 ≤ A := by
    dsimp only [A]
    apply Real.log_nonneg
    linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hK : 0 < K := by
    have hfrac : 0 ≤ A / Real.log 2 := div_nonneg hA hlog2.le
    dsimp only [K]
    linarith
  have hp : 0 ≤ p := slow_aux_exponent_nonneg d hd
  refine ⟨K ^ p, Real.rpow_pos_of_pos hK p, ?_⟩
  intro t ht ht'
  let l : ℝ := Real.log (Real.log (100 / t))
  let l' : ℝ := Real.log (Real.log (100 / (c * t)))
  have hl : 0 ≤ l := Real.log_nonneg (slow_aux_inner_log_one_le ht ht')
  have hcomp : l ≤ l' ∧ l' ≤ l + A := slow_aux_log_scale hc hc' ht ht'
  have hbase :
      1 + l' / Real.log (2 + l') ≤ K * (1 + l / Real.log (2 + l)) :=
    slow_aux_base_scale hl hcomp.1 hA hcomp.2
  have hbaset : 0 ≤ 1 + l / Real.log (2 + l) :=
    le_trans zero_le_one (slow_aux_base_ge_one hl)
  have hbasect : 0 ≤ 1 + l' / Real.log (2 + l') :=
    le_trans zero_le_one (slow_aux_base_ge_one (hl.trans hcomp.1))
  change (1 + l' / Real.log (2 + l')) ^ p ≤
    K ^ p * (1 + l / Real.log (2 + l)) ^ p
  calc
    (1 + l' / Real.log (2 + l')) ^ p ≤
        (K * (1 + l / Real.log (2 + l))) ^ p :=
      Real.rpow_le_rpow hbasect hbase hp
    _ = K ^ p * (1 + l / Real.log (2 + l)) ^ p := by
      rw [Real.mul_rpow hK.le hbaset]

end Packing
