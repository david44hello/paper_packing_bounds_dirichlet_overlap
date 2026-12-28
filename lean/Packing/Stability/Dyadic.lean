-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Section 3. From the geometric intersection bound to the double-shell sum.
module
public import Packing.Stability.DoubleShell

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal Asymptotics
namespace Packing.Stability
open Classical
variable {d : ℕ} {F S : Set (X d)} {M : ℝ} {U : X d → ℝ}

namespace Dyadic
variable {R b A : ℝ} {i j : ℕ}

def ratio : ℝ := ((2:ℝ)⁻¹) ^ ((1:ℝ)/8)
def width (b : ℝ) (i : ℕ) := b * 2^i

theorem ratio_pow : ratio^8 = 2⁻¹ := by
  unfold ratio
  rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ (2:ℝ)⁻¹)]
  norm_num

theorem ratio_mem : ratio ∈ Ioo (0:ℝ) 1 := by
  have h : 0 < ratio := by unfold ratio; positivity
  refine ⟨h,lt_of_not_ge fun he => ?_⟩
  have h' := one_le_pow₀ he (n := 8)
  rw [ratio_pow] at h'
  norm_num at h'

theorem width_identity (b : ℝ) (i : ℕ) : (ratio ^ i) ^ 8 * width b i = b := by
  rw [pow_right_comm,ratio_pow,width,inv_pow]
  field_simp

theorem sqrt_identity (hb : 0 < b) (i : ℕ) :
    (ratio ^ i) ^ 4 * Real.sqrt (width b i) = Real.sqrt b := by
  have hw : 0 < width b i := by unfold width; positivity
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, ← pow_mul, Real.sq_sqrt hb.le, Real.sq_sqrt hw.le]
  exact width_identity b i

theorem weight_two (hb : b ∈ Ioo (0 : ℝ) (1/8)) {s : ℝ} (hs : s ∈ Ico (width b i)
    (2 * width b i)) : width b i * ratio^i / 4 ≤ weight 2 b s := by
  have hp := hb.1
  have hw : 0 < width b i := by unfold width; positivity
  have hs0 := hw.trans_le hs.1
  have hq := ratio_mem.1
  have hqi := pow_le_one₀ hq.le ratio_mem.2.le (n := i)
  have hl := logFactor_ge (show b ∈ Ioc (0 : ℝ) 1 from ⟨hp,by linarith [hb.2]⟩)
  have hpow : ratio^i / 2 ≤ (b / s) ^ ((1:ℝ)/8) := by
    apply le_of_pow_le_pow_left₀ (by decide : 8 ≠ 0) (by positivity)
    rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ b / s)]
    norm_num only [Nat.cast_ofNat, one_div, inv_mul_cancel₀ (by norm_num : (8:ℝ) ≠ 0), Real.rpow_one]
    rw [div_pow, div_le_div_iff₀ (by norm_num) hs0]
    nlinarith only [width_identity b i, hp,
      mul_le_mul_of_nonneg_left hs.2.le (pow_nonneg (pow_nonneg hq.le i) 8)]
  unfold weight
  split
  · nlinarith [hs.1, mul_le_of_le_one_right hw.le hqi]
  · rw [ite_eq_left rfl]
    have hpos : 0 ≤ 1 / logFactor b := by positivity
    linarith only [mul_le_mul hs.1 (hpow.trans (le_add_of_nonneg_right hpos))
      (show 0 ≤ ratio^i / 2 by positivity) hs0.le]

theorem weight_high (hd : d ≠ 2) (hb : b ∈ Ioo (0 : ℝ) (1/8)) {s : ℝ}
    (hs : width b i ≤ s) : width b i / logFactor b ≤ weight d b s := by
  have hp := hb.1
  have hl := logFactor_ge (show b ∈ Ioc (0 : ℝ) 1 from ⟨hp,by linarith [hb.2]⟩)
  simp only [weight,ite_eq_right hd]
  split
  · exact (div_le_self (by unfold width; positivity) hl).trans hs
  · exact div_le_div_of_nonneg_right hs (zero_le_one.trans hl)

/-- In two dimensions use the square root of the larger width. -/
def intersectionCost (d : ℕ) (u v : ℝ) :=
  if d = 2 then min u v * Real.sqrt (max u v) / 16 else u * v

theorem angular_two (hb : 0 < b) (i j : ℕ) (hij : i ≤ j) :
    width b i * Real.sqrt (width b j) ≤
      (Real.sqrt b)⁻¹ * (ratio^i * ratio^j) * (width b i * ratio^i) * (width b j * ratio^j) := by
  have hv : 0 < width b j := by unfold width; positivity
  have hu : 0 < width b i := by unfold width; positivity
  have hq := ratio_mem.1
  have hpow := pow_le_pow_of_le_one hq.le ratio_mem.2.le hij
  have h := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hpow 2)
    (show 0 ≤ width b i * width b j * (ratio^j)^2 by positivity)
  simp only [mul_assoc]
  rw [le_inv_mul_iff₀ (by positivity)]
  have he : Real.sqrt b * (width b i * Real.sqrt (width b j)) =
      width b i * width b j * (ratio^j)^4 := by
    rw [← sqrt_identity hb j]
    linear_combination (width b i * (ratio^j)^4) * Real.sq_sqrt hv.le
  rw [he]
  linarith only [h]


theorem cell_weight (d : ℕ) (hb : b ∈ Ioo (0 : ℝ) (1/8))
    {s t : ℝ} (hs : s ∈ Ico (width b i) (2 * width b i))
    (ht : t ∈ Ico (width b j) (2 * width b j)) :
    intersectionCost d (width b i) (width b j) ≤
      cell d b ratio i j * (weight d b s * weight d b t) := by
  have hp := hb.1
  have hw : 0 < width b i := by unfold width; positivity
  have hv : 0 < width b j := by unfold width; positivity
  have hq := ratio_mem.1
  by_cases hd : d = 2
  · subst d
    simp only [intersectionCost, cell, ite_true]
    have hg : min (width b i) (width b j) * Real.sqrt (max (width b i) (width b j)) ≤
        (Real.sqrt b)⁻¹ * (ratio^i * ratio^j) * (width b i * ratio^i) * (width b j * ratio^j) := by
      rcases le_total i j with h|h
      · have hle : width b i ≤ width b j :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) h) hp.le
        rw [min_eq_left hle, max_eq_right hle]
        exact angular_two hp i j h
      · have hle : width b j ≤ width b i :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) h) hp.le
        rw [min_eq_right hle, max_eq_left hle]
        linarith only [angular_two hp j i h]
    have hprod := mul_le_mul (weight_two hb hs) (weight_two hb ht) (by positivity)
      ((show 0 ≤ width b i * ratio^i / 4 by positivity).trans (weight_two hb hs))
    linarith only [hg, mul_le_mul_of_nonneg_left hprod
      (show 0 ≤ (Real.sqrt b)⁻¹ * (ratio^i * ratio^j) by positivity)]
  · simp only [intersectionCost, cell, ite_eq_right hd]
    have hl := logFactor_ge (show b ∈ Ioc (0 : ℝ) 1 from ⟨hp,by linarith [hb.2]⟩)
    have hl' := zero_lt_one.trans_le hl
    have hprod := mul_le_mul (weight_high hd hb hs.1) (weight_high hd hb ht.1)
      (by positivity) ((show 0 ≤ width b i / logFactor b by positivity).trans (weight_high hd hb hs.1))
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hprod (sq_nonneg _))
    exact le_of_eq (by field_simp)

/-- Weighted count of a single dyadic intersection. -/
theorem cell_bound {k r : ℕ} (p : Fin k → Lattice d) (s : Fin r → Lattice d)
    (hb : b ∈ Ioo (0 : ℝ) (1/8))
    (T : Finset (Fin k × Fin r))
    (h1 : ∀ a ∈ T, deviation (wave R (p a.1)) ∈ Ico (width b i) (2 * width b i))
    (h2 : ∀ a ∈ T, deviation (wave R (s a.2)) ∈ Ico (width b j) (2 * width b j))
    (h3 : (∑ a ∈ T, ‖wave R (p a.1 - s a.2)‖^2) ≤
      A * R^d * intersectionCost d (width b i) (width b j)) :
    (∑ a ∈ T, pairWeight R b (p a.1) (s a.2)) ≤ A * R^d * cell d b ratio i j := by
  have hp := hb.1
  have hw : 0 < width b i := by unfold width; positivity
  have hv : 0 < width b j := by unfold width; positivity
  have hi : 0 < intersectionCost d (width b i) (width b j) := by
    unfold intersectionCost
    split <;> positivity
  rw [← mul_le_mul_iff_left₀ hi, Finset.sum_mul, mul_assoc (A * R^d)]
  rw [mul_comm (cell d b ratio i j) _, ← mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h3
    (show 0 ≤ cell d b ratio i j by have := ratio_mem.1; unfold cell; split <;> positivity))
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro a ha
  have hm (n : ℕ) : b ≤ width b n :=
    le_mul_of_one_le_right hp.le (one_le_pow₀ (by norm_num))
  have hpp := (weight_bounds d hb ((hm i).trans (h1 a ha).1)).1
  have hss := (weight_bounds d hb ((hm j).trans (h2 a ha).1)).1
  rw [pairWeight, div_mul_eq_mul_div, div_le_iff₀ (mul_pos hpp hss), mul_assoc]
  exact mul_le_mul_of_nonneg_left (cell_weight d hb (h1 a ha) (h2 a ha)) (sq_nonneg _)


theorem in_band {t : ℝ} (m : ℕ) (h : b ≤ t) (hu : t < width b m) :
    ∃ i ∈ Finset.range m, t ∈ Ico (width b i) (2 * width b i) := by
  induction m with
  | zero => simp [width] at hu; exact (hu.not_ge h).elim
  | succ m ih =>
    rcases lt_or_ge t (width b m) with hh|hh
    · obtain ⟨i,hi,he⟩ := ih hh
      exact ⟨i,Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hi)),he⟩
    · exact ⟨m,Finset.mem_range.mpr (by omega),hh, by
        simpa [width,pow_succ,mul_comm,mul_left_comm,mul_assoc] using hu⟩

variable {k r : ℕ}
abbrev Pairs (k r : ℕ) := Fin k × Fin r

def intersections (p : Fin k → Lattice d) (s : Fin r → Lattice d) (R b : ℝ)
    (T : Finset (Pairs k r)) (i j : ℕ) :=
  T.filter fun a => deviation (wave R (p a.1)) ∈ Ico (width b i) (2 * width b i) ∧
    deviation (wave R (s a.2)) ∈ Ico (width b j) (2 * width b j)

def far (p : Fin k → Lattice d) (s : Fin r → Lattice d) (R : ℝ)
    (T : Finset (Pairs k r)) := T.filter fun a =>
    1/2 ≤ deviation (wave R (p a.1)) ∨ 1/2 ≤ deviation (wave R (s a.2))

/-- The remaining single-shell estimate away from the sphere and the angular
intersection count. For fixed ξ the squared frequency is constant in the sum. -/
def Geometry (d : ℕ) (A R b : ℝ) : Prop :=
  ∃ m : ℕ, (m : ℝ) ≤ A * logFactor b ∧ 1/2 ≤ width b m ∧
  ∀ k r : ℕ, ∀ p : Fin k → Lattice d, ∀ s : Fin r → Lattice d,
    Function.Injective p → Function.Injective s →
    (∀ i, ‖wave R (p i)‖ ≤ 2 ∧ b ≤ deviation (wave R (p i))) →
    (∀ j, b ≤ deviation (wave R (s j))) →
    ∀ ξ : Lattice d,
      let T := (Finset.univ : Finset (Pairs k r)).filter fun a => p a.1 - s a.2 = ξ
      (∑ a ∈ far p s R T, pairWeight R b (p a.1) (s a.2)) ≤ A * R^d * logFactor b ^ 3 ∧
      ∀ i ∈ Finset.range m, ∀ j ∈ Finset.range m,
        (∑ a ∈ intersections p s R b T i j, ‖wave R (p a.1 - s a.2)‖^2) ≤
          A * R^d * intersectionCost d (width b i) (width b j)

theorem cell_bounds (hb : b ∈ Ioo (0 : ℝ) (1/8))
    (hg : Geometry d A R b) : CellBounds d A ratio R b := by
  obtain ⟨m,hm,hwidth,hg⟩ := hg
  intro k r p s hp hs hp' hs' ξ
  let T := (Finset.univ : Finset (Pairs k r)).filter fun a => p a.1 - s a.2 = ξ
  let w := fun a : Pairs k r => pairWeight R b (p a.1) (s a.2)
  let U := fun i j => intersections p s R b T i j
  obtain ⟨hfar,hnear⟩ := hg k r p s hp hs hp' hs' ξ
  have hn (a : Pairs k r) : 0 ≤ w a :=
    div_nonneg (sq_nonneg _) (mul_nonneg (weight_bounds d hb (hp' a.1).2).1.le
      (weight_bounds d hb (hs' a.2)).1.le)
  refine ⟨m,hm,?_⟩
  calc
    _ = ∑ a ∈ T, w a := rfl
    _ ≤ (∑ a ∈ far p s R T, w a) +
        ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, ∑ a ∈ U i j, w a := by
      unfold U intersections far
      simp_rw [Finset.sum_filter]
      conv_rhs =>
        rhs
        enter [2,i]
        rw [Finset.sum_comm]
      conv_rhs => rhs; rw [Finset.sum_comm]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun a ha => ?_
      split
      · exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ =>
          Finset.sum_nonneg fun _ _ => by split; exacts [hn a, le_rfl])
      · rename_i h
        rw [zero_add]
        push Not at h
        obtain ⟨i,hi,hi'⟩ := in_band m (hp' a.1).2 (h.1.trans_le hwidth)
        obtain ⟨j,hj,hj'⟩ := in_band m (hs' a.2) (h.2.trans_le hwidth)
        refine le_trans ?_ (Finset.single_le_sum (f := _) (fun _ _ =>
          Finset.sum_nonneg fun _ _ => by split; exacts [hn a, le_rfl]) hi)
        refine le_trans ?_ (Finset.single_le_sum (f := _) (fun _ _ => by
          split; exacts [hn a, le_rfl]) hj)
        simp [hi', hj']
    _ ≤ _ := by
      rw [dyadicCost, mul_add]
      refine add_le_add hfar ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j hj => cell_bound p s hb (U i j)
        (fun _ ha => (Finset.mem_filter.mp ha).2.1)
        (fun _ ha => (Finset.mem_filter.mp ha).2.2) (hnear i hi j hj)

end Dyadic
end Packing.Stability
