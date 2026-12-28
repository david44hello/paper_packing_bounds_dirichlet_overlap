-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Section 3. The one-shell estimate away from the sphere.
module
public import Packing.Stability.Tail

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal Asymptotics
namespace Packing.Stability
open Classical
variable {d : ℕ} {F S : Set (X d)} {M : ℝ} {U : X d → ℝ}

namespace Dyadic
open Radial
variable {R b : ℝ} {k r : ℕ}

def invWeight (R b : ℝ) (p : Lattice d) := (weight d b (deviation (wave R p)))⁻¹

theorem deviation_le (d : ℕ) (hb : b ∈ Ioo (0 : ℝ) (1/8)) {s : ℝ} (hs : b ≤ s) :
    s ≤ 2 * logFactor b * weight d b s := by
  have hp := hb.1.trans_le hs
  have hb0 := hb.1
  have hl := logFactor_ge (show b ∈ Ioc (0 : ℝ) 1 from ⟨hb.1,by linarith [hb.2]⟩)
  have hl' := zero_lt_one.trans_le hl
  unfold weight
  split
  · nlinarith
  split
  · have h := mul_nonneg (mul_nonneg hl'.le hp.le)
      (show 0 ≤ (b / s)^((1:ℝ)/8) by positivity)
    have he : logFactor b * s * (1 / logFactor b) = s := by field_simp
    linarith
  · field_simp
    linarith

theorem pair_away (hb : b ∈ Ioo (0 : ℝ) (1/8)) {p s : Lattice d}
    (hp : b ≤ deviation (wave R p)) (hs : b ≤ deviation (wave R s))
    (h : 1/2 ≤ deviation (wave R p) ∨ 1/2 ≤ deviation (wave R s)) :
    pairWeight R b p s ≤ 20 * logFactor b * (invWeight R b p + invWeight R b s) := by
  have hw : wave R (p-s) = wave R p - wave R s := by
    ext i
    simp [wave,mul_sub]
  have h1 (x : X d) : ‖x‖^2 ≤ deviation x + 1 := by
    unfold deviation
    linarith [le_abs_self (‖x‖^2 - 1)]
  have h2 : 1/2 ≤ deviation (wave R p) + deviation (wave R s) := by
    rcases h with h|h <;> linarith [hb.1]
  have hd := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (wave R p) (wave R s)) 2
  have h3 := sq_nonneg (‖wave R p‖ - ‖wave R s‖)
  have h4 : ‖wave R (p-s)‖^2 ≤ 10 * (deviation (wave R p) + deviation (wave R s)) := by
    rw [hw]
    linarith only [h2,h3,hd,h1 (wave R p),h1 (wave R s)]
  have hmp := (weight_bounds d hb hp).1
  have hms := (weight_bounds d hb hs).1
  unfold pairWeight invWeight
  field_simp
  linarith only [h4,deviation_le d hb hp,deviation_le d hb hs]


def radialA (d : ℕ) := 1 + (Real.log 2)⁻¹ + bandCost d
def oneCost (d : ℕ) := 4 * shellCost (radialA d) + 3^d
def farCost (d : ℕ) := 40 * oneCost d

theorem radialA_bound (d : ℕ) :
    0 < radialA d ∧ 1 + (Real.log 2)⁻¹ ≤ radialA d ∧ bandCost d ≤ radialA d := by
  have h := Real.log_pos (by norm_num : 1 < (2:ℝ))
  have hp : 0 < bandCost d := by unfold bandCost; positivity
  unfold radialA
  exact ⟨by positivity, by linarith, by linarith [inv_pos.mpr h]⟩

theorem inv_sum (I : Finset (Lattice d)) (hb : b ∈ Ioo (0 : ℝ) (1/8)) (hr : 1 ≤ R)
    (hR : R⁻¹ ≤ b) (hi : ∀ p ∈ I, b ≤ deviation (wave R p))
    (hc : (I.card : ℝ) ≤ 3^d * R^d) :
    (∑ p ∈ I, invWeight R b p) ≤ oneCost d * R^d * logFactor b ^ 2 := by
  have hp := hb.1
  have hR' := zero_lt_one.trans_le hr
  obtain ⟨m,hm,hw⟩ := widths hb
  obtain ⟨ha,h1,h2⟩ := radialA_bound d
  have hl := logFactor_ge (show b ∈ Ioc (0 : ℝ) 1 from ⟨hb.1,by linarith [hb.2]⟩)
  have hl' := zero_lt_one.trans_le hl
  have hcard (i) (_hi : i ∈ Finset.range m) :
      ((band R b i I).card : ℝ) ≤ radialA d * R^d * width b i := by
    have hw' : b ≤ width b i := le_mul_of_one_le_right hp.le (one_le_pow₀ (by norm_num))
    refine (band_card hr _ (hR.trans hw') ?_).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (by positivity)) (hp.le.trans hw'))
    intro p h
    obtain ⟨_,h,h'⟩ := Finset.mem_filter.mp h
    exact ⟨h.2,h'⟩
  have hnear := near_sum I hb hR' ha
    (hm.trans (mul_le_mul_of_nonneg_right h1 hl'.le)) hw hi hcard
  let P := fun p : Lattice d => |dispersion R p| < 1
  have hle (p) (hip : p ∈ I) :
      invWeight R b p ≤ 4 * logFactor b ^ 2 * densityWeight d b (dispersion R p) := by
    have hw' := (weight_bounds d hb (hi p hip)).1
    have hx := hp.trans_le (hi p hip)
    have hsq := pow_le_pow_left₀ hx.le (deviation_le d hb (hi p hip)) 2
    change (weight d b (deviation (wave R p)))⁻¹ ≤ 4 * logFactor b ^ 2 *
      (weight d b (deviation (wave R p)) / deviation (wave R p)^2)
    field_simp
    linarith only [hsq]
  have hsmall : (∑ p ∈ I.filter P, invWeight R b p) ≤
      4 * logFactor b ^ 2 * (shellCost (radialA d) * R^d) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hnear (by positivity))
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun p hmem => hle p (Finset.mem_filter.mp hmem).1
  have hlarge : (∑ p ∈ I.filter (fun p => ¬ P p), invWeight R b p) ≤ 3^d * R^d := by
    calc
      _ ≤ ∑ _p ∈ I.filter (fun p => ¬ P p), (1:ℝ) := by
        refine Finset.sum_le_sum fun p hmem => ?_
        have h : 1 ≤ deviation (wave R p) := le_of_not_gt (Finset.mem_filter.mp hmem).2
        rw [invWeight, weight, ite_eq_left h]
        exact inv_le_one_of_one_le₀ h
      _ ≤ _ := by
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
        exact (Nat.cast_le.mpr (Finset.card_filter_le _ _)).trans hc
  rw [← Finset.sum_filter_add_sum_filter_not I P, oneCost]
  linarith only [hsmall,hlarge,mul_le_mul_of_nonneg_left (one_le_pow₀ (n := 2) hl)
    (show 0 ≤ 3^d * R^d by positivity)]


theorem far_bound {p : Fin k → Lattice d} {s : Fin r → Lattice d}
    (hb : b ∈ Ioo (0 : ℝ) (1/8)) (hr : 1 ≤ R) (hR : R⁻¹ ≤ b)
    (hp : Function.Injective p) (hs : Function.Injective s)
    (hp' : ∀ i, ‖wave R (p i)‖ ≤ 2 ∧ b ≤ deviation (wave R (p i)))
    (hs' : ∀ j, b ≤ deviation (wave R (s j))) (ξ : Lattice d) :
    let T := (Finset.univ : Finset (Pairs k r)).filter fun a => p a.1 - s a.2 = ξ
    (∑ a ∈ far p s R T, pairWeight R b (p a.1) (s a.2)) ≤ farCost d * R^d * logFactor b^3 := by
  intro T
  let D := far p s R T
  let P := fun a : Pairs k r => p a.1
  let S := fun a : Pairs k r => s a.2
  have he (a) (ha : a ∈ D) : P a - S a = ξ :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
  have hpj : Set.InjOn P D := by
    intro a ha a' ha' h
    have hh := (he a ha).trans (he a' ha').symm
    rw [h] at hh
    exact Prod.ext (hp h) (hs (sub_right_inj.mp hh))
  have hsj : Set.InjOn S D := by
    intro a ha a' ha' h
    have hh := (he a ha).trans (he a' ha').symm
    rw [h] at hh
    exact Prod.ext (hp (sub_left_inj.mp hh)) (hs h)
  have hc : ((D.image P).card : ℝ) ≤ 3^d * R^d := by
    have h := ball_card hr (D.image P) 0 (by norm_num : (0:ℝ) ≤ 2) (by
      intro x hx
      obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hx
      rw [dist_zero_right]
      exact (hp' a.1).1)
    norm_num at h
    exact h
  have hc' : ((D.image S).card : ℝ) ≤ 3^d * R^d := by
    rw [Finset.card_image_of_injOn hsj, ← Finset.card_image_of_injOn hpj]
    exact hc
  have h1 := inv_sum (D.image P) hb hr hR (by
    intro x hx
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hx
    exact (hp' a.1).2) hc
  have h2 := inv_sum (D.image S) hb hr hR (by
    intro x hx
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hx
    exact hs' a.2) hc'
  rw [Finset.sum_image hpj] at h1
  rw [Finset.sum_image hsj] at h2
  have hl := logFactor_ge (show b ∈ Ioc (0 : ℝ) 1 from ⟨hb.1,by linarith [hb.2]⟩)
  have hle := mul_le_mul_of_nonneg_left (add_le_add h1 h2)
    (show 0 ≤ 20 * logFactor b by positivity)
  rw [← Finset.sum_add_distrib,Finset.mul_sum] at hle
  refine le_trans ?_ (hle.trans_eq ?_)
  · exact Finset.sum_le_sum fun a ha => pair_away hb (hp' a.1).2 (hs' a.2) (Finset.mem_filter.mp ha).2
  · unfold farCost
    ring

/-- The open geometric part of the double-shell estimate.
The square of the difference is constant on the chosen fibre. -/
def Angular (d : ℕ) (A R b : ℝ) : Prop :=
  ∀ k r : ℕ, ∀ p : Fin k → Lattice d, ∀ s : Fin r → Lattice d,
    Function.Injective p → Function.Injective s →
    (∀ i, ‖wave R (p i)‖ ≤ 2 ∧ b ≤ deviation (wave R (p i))) →
    (∀ j, b ≤ deviation (wave R (s j))) →
    ∀ ξ : Lattice d,
      let T := (Finset.univ : Finset (Pairs k r)).filter fun a => p a.1 - s a.2 = ξ
      ∀ i j : ℕ, width b i < 1 → width b j < 1 →
        (∑ a ∈ intersections p s R b T i j, ‖wave R (p a.1 - s a.2)‖^2) ≤
          A * R^d * intersectionCost d (width b i) (width b j)

theorem geometry {A : ℝ} (hA : 1 + (Real.log 2)⁻¹ ≤ A) (hA' : farCost d ≤ A)
    (hb : b ∈ Ioo (0 : ℝ) (1/8)) (hr : 1 ≤ R) (hR : R⁻¹ ≤ b)
    (hg : Angular d A R b) : Geometry d A R b := by
  obtain ⟨m,hm,hw⟩ := widths hb
  have hl := logFactor_ge (show b ∈ Ioc (0 : ℝ) 1 from ⟨hb.1,by linarith [hb.2]⟩)
  have hR' := zero_lt_one.trans_le hr
  have he : ∃ i, 1 ≤ width b i := ⟨m,hw⟩
  let t := Nat.find he
  have hsmall (i : ℕ) (hi : i ∈ Finset.range t) : width b i < 1 :=
    lt_of_not_ge (Nat.find_min he (Finset.mem_range.mp hi))
  refine ⟨t, (Nat.cast_le.mpr (Nat.find_min' he hw)).trans
    (hm.trans (mul_le_mul_of_nonneg_right hA (by positivity))),
    le_trans (by norm_num) (Nat.find_spec he), ?_⟩
  intro k r p s hp hs hp' hs' ξ
  refine ⟨(far_bound hb hr hR hp hs hp' hs' ξ).trans ?_,?_⟩
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA' (by positivity))
      (by positivity)
  · exact fun i hi j hj => hg k r p s hp hs hp' hs' ξ i j (hsmall i hi) (hsmall j hj)

end Dyadic
end Packing.Stability
