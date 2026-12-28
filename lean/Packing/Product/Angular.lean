-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Weighted translated shell estimates via the layer cake representation of the kernel.
module
public import Packing.Core
public import Packing.Product.Counting

@[expose] public noncomputable section
open MeasureTheory Set Filter
namespace Packing.Product

variable {n r : ℕ} {t a b e B : ℝ}

def shellConstant (r : ℕ) :=
  (2 * Real.pi)^r * L r * ((r : ℝ)/2) * 2 ^ ((r : ℝ)/2 - 1) * 13

theorem shellConstant_pos (r : ℕ) (hr : 2 ≤ r) : 0 < shellConstant r := by
  have : 0 < r := by omega
  have : 0 < L r := weyl_pos _ le_rfl
  unfold shellConstant
  positivity

theorem shell_upper (hr : 2 ≤ r) (ht : 0 < t) (ht' : t < 1/32) (ha : 0 ≤ a) :
    vol (shellSet t a r) ≤ shellConstant r * t := by
  rw [shell_vol r hr ht]
  have h : 1 ≤ (r : ℝ)/2 :=
    (le_div_iff₀ two_pos).mpr (by norm_num; exact_mod_cast hr)
  have hg := HeatDomain.power_gap (a := max (1+8*t-a) 0) (b := max (1-5*t-a) 0)
    h (le_max_right _ _) (max_le_max (by linarith) le_rfl) (show _ ≤ 2 by
      exact max_le (by linarith) (by norm_num))
  have hd : max (1+8*t-a) 0 - max (1-5*t-a) 0 ≤ 13*t := by
    rw [sub_le_iff_le_add, max_le_iff]
    constructor <;> linarith [le_max_left (1-5*t-a) 0, le_max_right (1-5*t-a) 0]
  have hL : 0 < L r := weyl_pos _ le_rfl
  unfold shellConstant
  have hh := hg.trans (mul_le_mul_of_nonneg_left hd (by positivity))
  linarith only [mul_le_mul_of_nonneg_left hh
    (show 0 ≤ (2*Real.pi)^r * L r by positivity)]

theorem shell_bounded (r : ℕ) (t a : ℝ) : Bornology.IsBounded (shellSet t a r) := by
  refine (Metric.isBounded_closedBall (x := (0:X r)) (r := Real.sqrt (1+8*t-a))).subset ?_
  intro p hp
  rw [Metric.mem_closedBall, dist_zero_right]
  exact Real.le_sqrt_of_sq_le (le_sub_iff_add_le.mpr hp.2)

theorem angular_le (l : X r) (ht : 0 < t) {c : ℝ}
    (hc : ∀ p ∈ shellSet t a r, (weight t (‖p-l‖^2+b))⁻¹ ≤ c) :
    angular r t a b l ≤ vol (shellSet t a r) * c := by
  have hm := shell_meas t a r
  have hf := (integrable_indicator_iff hm).mp
    (shifted_test (a := a) (b := b) ht l).integrable
  have hg := setIntegral_mono_on hf (integrableOn_const (C := c)
    (shell_bounded r t a).measure_lt_top.ne) hm hc
  rw [setIntegral_const, smul_eq_mul] at hg
  exact hg

theorem angular_far (l : X r) (ht : 0 < t) (ht' : t < 1/32)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hl : 4 < ‖l‖) :
    angular r t a b l ≤ vol (shellSet t a r) * (8*t/‖l‖^2) := by
  apply angular_le l ht
  intro p hp
  have h1 : ‖p‖ ≤ 2 := by nlinarith [hp.2, norm_nonneg p]
  have h2 : ‖l‖ / 2 ≤ ‖p-l‖ := by
    linarith [norm_sub_norm_le l p, norm_sub_rev l p]
  have h3 : ‖l‖^2 ≤ 8 * |‖p-l‖^2+b-1| := by
    nlinarith [le_abs_self (‖p-l‖^2+b-1), pow_le_pow_left₀ (by positivity) h2 2]
  rw [← one_div, div_le_div_iff₀ (weight_pos ht _) (by positivity)]
  unfold weight
  field_simp
  nlinarith

theorem inv_integral {t : ℝ} (ht : 0 < t) :
    (∫ u in Ioc (0:ℝ) 1, (u+t)⁻¹) = Real.log ((1+t)/t) := by
  rw [← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_add_right (fun u : ℝ => u⁻¹),
    zero_add, integral_inv_of_pos ht (by positivity)]

theorem root_integral :
    (∫ u in Ioc (0:ℝ) 1, u ^ (-(1/2:ℝ))) = 2 := by
  rw [← intervalIntegral.integral_of_le zero_le_one, integral_rpow (Or.inl (by norm_num)),
    Real.one_rpow, Real.zero_rpow (by norm_num)]
  norm_num

def level (t a b : ℝ) (l : X r) (u : ℝ) :=
  vol {p : X r | u ≤ shifted t a b l p}

theorem level_shell {l : X r} {u : ℝ} (hu : 0 < u) :
    {p : X r | u ≤ shifted t a b l p} ⊆ shellSet t a r := by
  intro p hp
  by_contra h
  have h' : u ≤ shifted t a b l p := hp
  rw [shifted, indicator_of_notMem h] at h'
  exact hu.not_ge h'

theorem angular_layers (l : X r) (ht : 0 < t) :
    angular r t a b l = ∫ u in Ioc (0:ℝ) 1, level t a b l u := by
  have h := shifted_test (a := a) (b := b) ht l
  have h' := h.integrable.integral_eq_integral_Ioc_meas_le (M := 1)
    (ae_of_all _ fun p => (h.bound p).1) (ae_of_all _ fun p => (h.bound p).2)
  rw [shifted, integral_indicator (shell_meas t a r)] at h'
  exact h'

def levelFactor (r : ℕ) (x : ℝ) := if r = 2 then Real.sqrt x else x

def Slabs (r : ℕ) (e B : ℝ) : Prop :=
  ∀ t, admissible e t → ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → radiusOK r e a →
  ∀ l : X r, 0 < ‖l‖ → ‖l‖ ≤ 4 → ∀ u ∈ Ioc (0:ℝ) 1,
    level t a b l u ≤ B * t * levelFactor r (t / (u * ‖l‖))


theorem integrate_layers {l : X r} (ht : 0 < t) (c : ℝ) (f : ℝ → ℝ)
    (h : ∀ u ∈ Ioc (0:ℝ) 1, level t a b l u ≤ c * f u)
    (hf : (∫ u in Ioc (0:ℝ) 1, f u) ≠ 0) :
    angular r t a b l ≤ c * ∫ u in Ioc (0:ℝ) 1, f u := by
  rw [angular_layers _ ht, ← integral_const_mul]
  have hi : IntegrableOn f (Ioc (0:ℝ) 1) := by
    by_contra hn
    exact hf (integral_undef hn)
  apply integral_mono_of_nonneg (ae_of_all _ fun _ => ENNReal.toReal_nonneg)
    (hi.integrable.const_mul c)
  exact (ae_restrict_mem measurableSet_Ioc).mono h

theorem level_cost {l : X r} {u : ℝ} (hu : 0 < u)
    (hB : shellConstant r ≤ B) (hr : 2 ≤ r) (ht : 0 < t) (ht' : t < 1/32)
    (ha : 0 ≤ a) : level t a b l u ≤ B*t :=
  (ENNReal.toReal_mono (shell_bounded r t a).measure_lt_top.ne (measure_mono (level_shell hu))).trans
    ((shell_upper hr ht ht' ha).trans (mul_le_mul_of_nonneg_right hB ht.le))

theorem shifted_planar (ht : admissible e t) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hok : radiusOK 2 e a) (l : X 2) (hl : 0 < ‖l‖) (hu : ‖l‖ ≤ 4)
    (h : Slabs 2 e B) :
    angular 2 t a b l ≤ B * t * (Real.sqrt t / Real.sqrt ‖l‖) * 2 := by
  rw [← root_integral]
  apply integrate_layers ht.1 _ _ _ (by rw [root_integral]; norm_num)
  intro u hm
  refine (h _ ht a b ha hb hok l hl hu u hm).trans_eq ?_
  have h0 := hm.1
  have h1 := ht.1
  simp only [levelFactor, ↓reduceIte]
  rw [Real.sqrt_div h1.le, Real.sqrt_mul h0.le, Real.rpow_neg h0.le, ← Real.sqrt_eq_rpow]
  ring

theorem shifted_high (hr : 2 ≤ r) (hne : r ≠ 2) (ht : admissible e t)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hok : radiusOK r e a)
    (l : X r) (hl : 0 < ‖l‖) (hu : ‖l‖ ≤ 4)
    (hB : shellConstant r ≤ B) (h : Slabs r e B) :
    angular r t a b l ≤ 5 * B * t * psi r t / ‖l‖ := by
  have ht0 := ht.1
  have hBp := (shellConstant_pos r hr).trans_le hB
  have hn : 0 < Real.log ((1+t)/t) := Real.log_pos ((one_lt_div ht0).mpr (by linarith))
  have hlo := Real.log_le_log (show 0 < (1+t)/t by positivity)
    (show (1+t)/t ≤ Real.exp 1 / t by
      exact div_le_div_of_nonneg_right (by linarith [Real.add_one_le_exp 1, ht.2.1]) ht0.le)
  have h1 : angular r t a b l ≤ 5*B*t*t/‖l‖ * ∫ u in Ioc (0:ℝ) 1, (u+t)⁻¹ := by
    apply integrate_layers ht0 _ _ _ (by rw [inv_integral ht0]; exact hn.ne')
    intro u hm
    have h0 := hm.1
    have h2 := h _ ht a b ha hb hok l hl hu u hm
    rw [levelFactor, ite_eq_right hne, ← mul_div_assoc, le_div_iff₀ (mul_pos h0 hl)] at h2
    have h3 := mul_le_mul (level_cost (b := b) (l := l) h0 hB hr ht0 ht.2.1 ha)
      hu hl.le (mul_pos hBp ht0).le
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), le_div_iff₀ hl]
    linarith only [h2, mul_le_mul_of_nonneg_right h3 ht0.le]
  rw [inv_integral ht0] at h1
  rw [psi, ite_eq_right hne]
  exact h1.trans ((mul_le_mul_of_nonneg_left hlo (by positivity)).trans_eq (by ring))


theorem profile_far {s : ℝ} (r : ℕ) (ht : 0 < t) (ht' : t < 1) (hs : 4 < s) :
    1 ≤ 8 * profile r t s * s ^ 2 := by
  have hs0 : 0 < s := by linarith
  unfold profile
  split
  · have hs1 : 1 ≤ Real.sqrt s := Real.one_le_sqrt.mpr (by linarith)
    rw [← mul_div_assoc, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    have h := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (show 1 + Real.sqrt s ≤ 2*Real.sqrt s by linarith) 3)
      (Real.sqrt_nonneg s)
    have h4 : Real.sqrt s ^ 4 = s^2 := by
      rw [show 4 = 2 * 2 by decide, pow_mul, Real.sq_sqrt hs0.le]
    linarith only [h,h4]
  · rw [← mul_div_assoc, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right ht'.le hs0.le]

theorem psi_ge (r : ℕ) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) : t ≤ psi r t := by
  unfold psi
  split
  · nlinarith [Real.sq_sqrt ht.le, Real.sqrt_nonneg t]
  · exact le_mul_of_one_le_right ht.le (log_ge_one ht ht1)

theorem angular_from_slabs (hr : 2 ≤ r)
    (hB : shellConstant r ≤ B) (h : Slabs r e B) : Angular r e (200 * B / (2 * Real.pi)^r) := by
  intro t ht a b ha hb _ hok l hl
  have ht0 := ht.1
  have h1 : t < 1 := by linarith [ht.2.1]
  have hBp := (shellConstant_pos r hr).trans_le hB
  have hl0 := psi_pos r ht0 h1.le
  have hvol := (shell_upper hr ht0 ht.2.1 ha).trans (mul_le_mul_of_nonneg_right hB ht0.le)
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rcases le_or_gt ‖l‖ 4 with hs|hs
  · by_cases he : r = 2
    · subst r
      have hh := shifted_planar ht ha hb hok l hl hs h
      have hs2 : Real.sqrt ‖l‖ ≤ 2 := by nlinarith [Real.sq_sqrt hl.le]
      have hd : 2 * (1 + Real.sqrt ‖l‖)^3 ≤ 200 := by
        linarith [pow_le_pow_left₀ (by positivity) (show 1+Real.sqrt ‖l‖ ≤ 3 by linarith) 3]
      refine hh.trans ?_
      simp only [profile, psi, ↓reduceIte]
      field_simp
      linarith
    · have hh := shifted_high hr he ht ha hb hok l hl hs hB h
      rw [profile, ite_eq_right he, ← mul_div_assoc, le_div_iff₀ (by positivity)]
      have hc : angular r t a b l ≤ B * t :=
        (angular_le l ht0 (fun _ _ => inv_le_one_of_one_le₀
          (le_add_of_nonneg_right (by positivity)))).trans (by simpa using hvol)
      have hg := mul_le_mul_of_nonneg_right hc ht0.le
      have hw := mul_le_mul_of_nonneg_left (psi_ge r ht0 h1.le) (mul_pos hBp ht0).le
      have hj := (le_div_iff₀ hl).mp hh
      have h5 : angular r t a b l * (t + ‖l‖) ≤ 6 * B * t * psi r t := by
        linarith only [hg, hw, hj]
      have h6 := mul_le_mul h5 (show 1 + ‖l‖ ≤ 5 by linarith) (by positivity) (by positivity)
      linarith only [h6, mul_nonneg (mul_pos hBp ht0).le hl0.le]
  · refine (angular_far l ht0 ht.2.1 ha hb hs).trans ?_
    refine (mul_le_mul_of_nonneg_right hvol (by positivity)).trans ?_
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    have h8 := mul_le_mul_of_nonneg_left (profile_far r ht0 h1 hs)
      (show 0 ≤ B * t * psi r t by positivity)
    linarith only [h8, mul_le_mul_of_nonneg_left (psi_ge r ht0 h1.le) (mul_pos hBp ht0).le,
      mul_nonneg (mul_pos hBp ht0).le hl0.le]



end Packing.Product
