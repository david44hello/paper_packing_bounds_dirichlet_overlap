-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Choose the polynomial degree, balance the covering cost and control the Taylor remainder.
module
public import Packing.Core

@[expose] public noncomputable section
open Real
namespace Packing.Filler

variable {d K : ℕ} {t H b : ℝ}

def width (d K : ℕ) : ℝ := (K : ℝ) ^ (1 - 1 / (d : ℝ))
def err (H b : ℝ) (K : ℕ) : ℝ := 2 * (H * b / K) ^ K

theorem width_pow (hd : 2 ≤ d) (hK : 1 ≤ K) :
    width d K ^ d = (K : ℝ) ^ (d - 1) := by
  have hp : (0 : ℝ) < d := by positivity
  unfold width
  rw [← Real.rpow_mul_natCast (by positivity), ← Real.rpow_natCast (K : ℝ) (d - 1)]
  congr 1
  rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
  field_simp

private theorem log_base (l : ℝ) (hl : 0 ≤ l) :
    √(2 + l) ≤ 2 * (1 + l / log (2 + l)) := by
  have hp : 0 < log (2 + l) := log_pos (by linarith)
  have hx := Real.sqrt_nonneg (2 + l)
  have hx1 : 1 ≤ √(2 + l) := Real.one_le_sqrt.mpr (by linarith)
  have hs := Real.sq_sqrt (by linarith : 0 ≤ 2 + l)
  have hlog := log_le_sub_one_of_pos (show 0 < √(2 + l) by linarith)
  rw [log_sqrt (by linarith)] at hlog
  by_cases hh : √(2 + l) ≤ 2
  · linarith [div_nonneg hl hp.le]
  have : (√(2 + l) - 2) / 2 ≤ l / log (2 + l) := by
    rw [le_div_iff₀ hp]
    nlinarith [mul_nonneg (by linarith : 0 ≤ √(2 + l) - 2)
      (by linarith : 0 ≤ 2 * √(2 + l) - log (2 + l))]
  linarith

private theorem log_budget (hd : 2 ≤ d) (hH : 0 < H)
    (ht : 0 < t) (ht' : t < 1 / 32) (hk : 1 ≤ (K : ℝ))
    (hkH : 2 * d * log H ≤ log K)
    (hkl : (d : ℝ) * log (log (100 / t)) ≤ K * log K) :
    err H (width d K) K ^ 2 * log (2 / t) ≤ 4 := by
  have hp : (0 : ℝ) < d := by positivity
  have hk0 : 0 < (K : ℝ) := by linarith
  have hbp : 0 < width d K := by unfold width; positivity
  have hlt : 0 < log (2 / t) := log_pos ((lt_div_iff₀ ht).2 (by linarith))
  have hl : log (log (2 / t)) ≤ log (log (100 / t)) :=
    log_le_log hlt (log_le_log (by positivity) (by gcongr; norm_num))
  have h : ((H * width d K / K) ^ K) ^ 2 * log (2 / t) ≤ 1 := by
    rw [← log_le_log_iff (by positivity) (by positivity), log_mul (by positivity) hlt.ne',
      log_pow, log_pow, log_div (by positivity) hk0.ne', log_mul hH.ne' hbp.ne',
      width, log_rpow hk0, log_one]
    push_cast
    apply le_of_mul_le_mul_left _ hp
    have h1 := mul_le_mul_of_nonneg_left hkH hk0.le
    have h2 := (mul_le_mul_of_nonneg_left hl hp.le).trans hkl
    field_simp
    nlinarith
  unfold err
  rw [mul_pow, mul_assoc]
  linarith

/-- A uniform multiple of the paper's slow factor suffices for all small t. -/
theorem choose_width (hd : 2 ≤ d) (hH : 1 ≤ H) :
    ∃ W : ℝ, 0 < W ∧ ∀ t : ℝ, 0 < t → t < 1 / 32 →
      ∃ K : ℕ, 1 ≤ K ∧ 1 ≤ width d K ∧ width d K ≤ W * slow d t ∧
        H * width d K ≤ K ∧ err H (width d K) K ^ 2 * log (2 / t) ≤ 4 := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hp : (0 : ℝ) < d := by linarith
  have hH0 : 0 < H := by linarith
  let A := 2 * (d : ℝ) + exp (2 * d * log H)
  have ha : 2 * (d : ℝ) ≤ A := le_add_of_nonneg_right (exp_pos _).le
  have ha1 : 1 ≤ A := by linarith
  refine ⟨A + 1, by linarith, ?_⟩
  intro t ht ht'
  let l := log (log (100 / t))
  have hl : 0 ≤ l := by
    apply log_nonneg
    apply (le_log_iff_exp_le (by positivity)).2
    exact exp_one_lt_three.le.trans ((le_div_iff₀ ht).2 (by linarith))
  have hl' : 0 < log (2 + l) := log_pos (by linarith)
  let B := 1 + l / log (2 + l)
  have hB : 1 ≤ B := le_add_of_nonneg_right (by positivity)
  let K := ⌈A * B⌉₊
  have hk : A * B ≤ (K : ℝ) := Nat.le_ceil _
  have hka : A ≤ K := (le_mul_of_one_le_right (by linarith : 0 ≤ A) hB).trans hk
  have hk1 := ha1.trans hka
  have hk0 : 0 < (K : ℝ) := by linarith
  have hku : (K : ℝ) ≤ (A + 1) * B := by
    have hlt : (K : ℝ) < A * B + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have hke : 2 * d * log H ≤ log K := by
    rw [le_log_iff_exp_le hk0]
    exact le_trans (le_add_of_nonneg_left (by positivity : (0 : ℝ) ≤ 2 * d)) hka
  have hkB : 2 * (d : ℝ) * B ≤ K :=
    (mul_le_mul_of_nonneg_right ha (by linarith : 0 ≤ B)).trans hk
  have hls : log (2 + l) / 2 ≤ log K := by
    rw [← log_sqrt (by linarith)]
    apply log_le_log (by positivity)
    exact (log_base l hl).trans ((mul_le_mul_of_nonneg_right
      (by linarith : (2 : ℝ) ≤ 2 * d) (by linarith : 0 ≤ B)).trans hkB)
  have hkl : (d : ℝ) * l ≤ K * log K := by
    calc
      _ ≤ (2 * (d : ℝ) * B) * (log (2 + l) / 2) := by
        unfold B
        field_simp
        nlinarith
      _ ≤ _ := mul_le_mul hkB hls (by positivity) hk0.le
  have he : 0 ≤ 1 - 1 / (d : ℝ) := sub_nonneg.mpr ((div_le_iff₀ hp).2 (by linarith))
  refine ⟨K, by exact_mod_cast hk1, one_le_rpow hk1 he, ?_, ?_,
    log_budget hd hH0 ht ht' hk1 hke hkl⟩
  · change (K : ℝ) ^ (1 - 1 / (d : ℝ)) ≤ (A + 1) * B ^ (1 - 1 / (d : ℝ))
    refine (Real.rpow_le_rpow hk0.le hku he).trans ?_
    rw [Real.mul_rpow (by linarith) (by linarith)]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le (by linarith)
      (by linarith [one_div_pos.mpr hp])) (by positivity)
  · rw [← log_le_log_iff (by unfold width; positivity) hk0,
      log_mul hH0.ne' (by unfold width; positivity), width, log_rpow hk0]
    have hlog := Real.log_nonneg hH
    field_simp
    nlinarith

def taylor (K : ℕ) (z : ℂ) := ∑ m ∈ Finset.range K, z ^ m / m.factorial

theorem taylor_bound (hK : 1 ≤ K) (h : H * b ≤ K) {z : ℂ}
    (hz : 3 * ‖z‖ ≤ H * b) : ‖Complex.exp z - taylor K z‖ ≤ err H b K := by
  have hk : 1 ≤ (K : ℝ) := by exact_mod_cast hK
  have hk0 : 0 < (K : ℝ) := by linarith
  have hf : ((K : ℝ) / exp 1) ^ K ≤ K.factorial := by
    apply le_trans _ (Stirling.le_factorial_stirling K)
    apply le_mul_of_one_le_left (by positivity)
    apply Real.one_le_sqrt.mpr
    nlinarith [Real.pi_gt_three]
  have he : ‖z‖ / K.succ ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    push_cast
    linarith
  refine (Complex.exp_bound' he).trans ?_
  rw [mul_comm, err]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine (div_le_div_of_nonneg_left (by positivity) (by positivity) hf).trans ?_
  rw [← div_pow]
  apply pow_le_pow_left₀ (by positivity)
  rw [div_div_eq_mul_div]
  exact div_le_div_of_nonneg_right
    ((mul_le_mul_of_nonneg_left Real.exp_one_lt_three.le (norm_nonneg z)).trans
      (by linarith)) hk0.le

def wave (a : ℝ) : ℂ := Complex.exp (Complex.I * a)

/-- The first approximation keeps the central phase and replaces radius r by one.
The parameter a is the dot product against the unit direction. -/
theorem radial_bound {a r : ℝ} (hr : 0 ≤ r) (ha : |a| ≤ H * b) :
    ‖wave (r * a) - wave a‖ ^ 2 ≤ (H * b) ^ 2 * (r ^ 2 - 1) ^ 2 := by
  have hw : ‖wave a‖ = 1 := by simp [wave, Complex.norm_exp]
  have he : wave (r * a) - wave a = (wave ((r - 1) * a) - 1) * wave a := by
    unfold wave
    rw [sub_mul, one_mul, ← Complex.exp_add]
    push_cast
    ring_nf
  have h : |r - 1| ≤ |r ^ 2 - 1| := by
    rw [show r ^ 2 - 1 = (r - 1) * (r + 1) by ring, abs_mul, abs_of_nonneg
      (show 0 ≤ r + 1 by linarith)]
    exact le_mul_of_one_le_right (abs_nonneg _) (by linarith)
  rw [he, norm_mul, hw, mul_one, ← mul_pow, ← sq_abs (H * b * (r ^ 2 - 1)),
    abs_mul, abs_of_nonneg ((abs_nonneg _).trans ha), mul_comm (H * b)]
  apply pow_le_pow_left₀ (norm_nonneg _)
  refine (Real.norm_exp_I_mul_ofReal_sub_one_le (x := (r - 1) * a)).trans ?_
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul h ha (abs_nonneg _) (abs_nonneg _)

end Packing.Filler
