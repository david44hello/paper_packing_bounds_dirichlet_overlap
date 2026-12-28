-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Geometric summation for finite frequency sets and both angular exponents.
module
public import Packing.Core

@[expose] public noncomputable section
open MeasureTheory Set
namespace Packing.Filler

variable {ι : Type} {w x v : ι → ℝ} {A M t : ℝ}

def Growth (x w : ι → ℝ) (t M : ℝ) : Prop :=
  ∀ r, t ≤ r → ∀ s : Finset ι, (∀ i ∈ s, x i ≤ r) → (∑ i ∈ s, w i) ≤ M * r

theorem scales (ht : 0 < t) (ht' : t < 1 / 32) :
    ∃ n : ℕ, 4 ≤ (4 : ℝ) ^ n * t ∧ (4 : ℝ) ^ n * t ≤ 16 ∧
      (4 * (n : ℝ) + 1) ≤ 16 * Real.log (2 / t) := by
  have h4 : 1 < Real.log 4 := (Real.lt_log_iff_exp_lt (by norm_num)).mpr
    (Real.exp_one_lt_three.trans (by norm_num))
  have h4' : 0 < Real.log 4 := by linarith
  have h2 : 1 < Real.log (2 / t) := (Real.lt_log_iff_exp_lt (by positivity)).mpr
    (Real.exp_one_lt_three.trans ((lt_div_iff₀ ht).mpr (by linarith)))
  let n := ⌈Real.log (4 / t) / Real.log 4⌉₊
  have hp : 0 < Real.log (4 / t) := Real.log_pos ((lt_div_iff₀ ht).mpr (by linarith))
  have hlow := (div_le_iff₀ h4').mp (show Real.log (4 / t) / Real.log 4 ≤ (n : ℝ)
    from Nat.le_ceil _)
  have hhigh : (n : ℝ) < Real.log (4 / t) / Real.log 4 + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hhigh' := (lt_div_iff₀ h4').mp (sub_lt_iff_lt_add.mpr hhigh)
  have hlog : Real.log (4 / t) = Real.log (2 / t) + Real.log 2 := by
    rw [← Real.log_mul (by positivity) (by norm_num)]
    congr 1
    ring
  refine ⟨n, ?_, ?_, ?_⟩
  · rw [← div_le_iff₀ ht, ← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow]
    exact hlow
  · rw [← Real.log_le_log_iff (by positivity) (by norm_num), Real.log_mul (by positivity) ht.ne',
      Real.log_pow, show (16 : ℝ) = 4 ^ 2 by norm_num, Real.log_pow]
    rw [Real.log_div (by norm_num) ht.ne'] at hhigh'
    push_cast
    linarith
  · have h := div_le_self hp.le h4.le
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

/-- Sum up to the scale 4^n t. The two majorants are square root and
linear decay in t/r, respectively. The linear case also gives the singular
radial moment bound for the low modes. -/
theorem annuli (root : Bool) (ht : 0 < t) (hA : 0 ≤ A) (hM : 0 ≤ M)
    (hw : Growth x w t M) (h0 : ∀ i, v i ≤ A * w i)
    (h1 : ∀ r, t ≤ r → ∀ i, r < x i →
      v i ≤ A * (if root then Real.sqrt (t / r) else t / r) * w i)
    (n : ℕ) (s : Finset ι) (hs : ∀ i ∈ s, x i ≤ 4 ^ n * t) :
    (∑ i ∈ s, v i) ≤ A * M * t * (if root then 4 * (2 : ℝ) ^ n else 4 * (n : ℝ) + 1) := by
  classical
  induction n generalizing s with
  | zero =>
    simp only [pow_zero, one_mul] at hs
    refine (Finset.sum_le_sum (s := s) fun i _ => h0 i).trans ?_
    rw [← Finset.mul_sum]
    apply (mul_le_mul_of_nonneg_left (hw t le_rfl s hs) hA).trans
    rw [← mul_assoc]
    apply le_mul_of_one_le_right (by positivity)
    split <;> norm_num
  | succ n ih =>
    let r := 4 ^ n * t
    have hr : t ≤ r := le_mul_of_one_le_left ht.le (one_le_pow₀ (by norm_num))
    have hr0 := ht.trans_le hr
    let lo := s.filter fun i => x i ≤ r
    let hi := s.filter fun i => ¬ x i ≤ r
    have hl := ih lo fun i hi' => (Finset.mem_filter.mp hi').2
    have hhi := Finset.sum_le_sum (s := hi) fun i hi' =>
      h1 r hr i (lt_of_not_ge (Finset.mem_filter.mp hi').2)
    rw [← Finset.mul_sum] at hhi
    have hm := hw (4 ^ (n + 1) * t) (le_mul_of_one_le_left ht.le
      (one_le_pow₀ (by norm_num))) hi (fun i hi' => hs i (Finset.mem_filter.mp hi').1)
    have hh := hhi.trans (mul_le_mul_of_nonneg_left hm (by split <;> positivity))
    rw [← Finset.sum_filter_add_sum_filter_not s (fun i => x i ≤ r)]
    refine (add_le_add hl hh).trans_eq ?_
    have h4 : (4 : ℝ) ^ n = (2 ^ n) ^ 2 := by
      rw [← pow_mul, mul_comm n, pow_mul]
      norm_num
    have hsqrt : Real.sqrt (t / r) = ((2 : ℝ) ^ n)⁻¹ := by
      rw [show t / r = ((2 : ℝ) ^ n)⁻¹ ^ 2 by unfold r; rw [h4]; field_simp,
        Real.sqrt_sq (by positivity)]
    split
    · rw [hsqrt, pow_succ (4 : ℝ), pow_succ (2 : ℝ), h4]
      field_simp
      ring
    · unfold r
      rw [pow_succ]
      push_cast
      field_simp
      ring

theorem far_sum (ht : 0 < t) (hA : 0 ≤ A) (hM : 0 ≤ M) (hw : Growth x w t M)
    (hf : ∀ i, t ≤ x i → v i ≤ A / x i ^ 2 * w i) (hn : ∀ i, 0 ≤ w i)
    (s : Finset ι) {r : ℝ} (hr : t ≤ r) (hs : ∀ i ∈ s, r ≤ x i) :
    (∑ i ∈ s, v i) ≤ 4 * A * M / r := by
  classical
  induction s using Finset.strongInductionOn generalizing r with
  | _ s ih =>
    have hr' := ht.trans_le hr
    rcases s.eq_empty_or_nonempty with h | h
    · rw [h, Finset.sum_empty]
      positivity
    obtain ⟨i, hi, hmin⟩ := s.exists_min_image x h
    have hi' := hs i hi
    have hx := hr'.trans_le hi'
    let upper := s.filter fun j => ¬ x j ≤ 2 * x i
    have hu : upper ⊂ s := ⟨Finset.filter_subset _ _, fun h' =>
      (Finset.mem_filter.mp (h' hi)).2 (by linarith)⟩
    have hh := ih upper hu (r := 2 * x i) (by linarith)
      (fun j hj => le_of_not_ge (Finset.mem_filter.mp hj).2)
    let lower := s.filter fun j => x j ≤ 2 * x i
    have hl : ∀ j ∈ lower, v j ≤ A / x i ^ 2 * w j := by
      intro j hj
      have hj' := (Finset.mem_filter.mp hj).1
      refine (hf j (hr.trans (hs j hj'))).trans (mul_le_mul_of_nonneg_right ?_ (hn j))
      exact div_le_div_of_nonneg_left hA (by positivity) (pow_le_pow_left₀ hx.le (hmin j hj') _)
    have hlow := Finset.sum_le_sum hl
    rw [← Finset.mul_sum] at hlow
    have hcost := hlow.trans (mul_le_mul_of_nonneg_left
      (hw _ (by linarith : t ≤ 2 * x i) lower (fun j hj => (Finset.mem_filter.mp hj).2))
      (by positivity))
    rw [← Finset.sum_filter_add_sum_filter_not s (fun j => x j ≤ 2 * x i)]
    refine (add_le_add hcost hh).trans ?_
    apply le_trans _ (div_le_div_of_nonneg_left (by positivity) hr' hi')
    field_simp
    nlinarith

end Packing.Filler
