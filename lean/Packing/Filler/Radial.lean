-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Deduce both radial moment estimates from unweighted normalized shell counts.
module
public import Packing.Core
public import Packing.Filler.Annuli
public import Packing.Filler.Rows

@[expose] public noncomputable section
open MeasureTheory Set
namespace Packing.Filler

variable {d : ℕ} {B : Band} {R γ t C : ℝ}

/-- Absolute energy deviation on the finite low band. -/
def Band.delta (B : Band) (i : Fin B.size) := |B.radius i ^ 2 - 1|

/-- Unweighted lattice counting data, with the ordinary R^(-d) mass.
The shell count is only needed at radii ≥ t and imposes no estimate on
the singular multiplier. -/
structure LowBand (B : Band) (d : ℕ) (R γ t C : ℝ) where
  idx : Fin B.size → Lattice d
  inj : Function.Injective idx
  radius : ∀ i, B.radius i = ‖frequency R (idx i)‖
  weight : ∀ i, B.weight i * shiftM R γ t (idx i) = (R ^ d)⁻¹
  retained : ∀ i, -t < excess R (idx i)
  bounded : ∀ i, B.delta i ≤ C
  total : (∑ _i : Fin B.size, (R ^ d)⁻¹) ≤ C
  count : Growth B.delta (fun _ => (R ^ d)⁻¹) t C

theorem LowBand.control (h : LowBand B d R γ t C) (ht : 0 < t) (hg : 0 < γ)
    (hg' : γ < 1 / 4) (i : Fin B.size) :
    B.weight i * (t + B.delta i) ≤ 8 / γ * (R ^ d)⁻¹ := by
  have hw := mul_le_mul_of_nonneg_left (compare_weights ht hg hg' (h.retained i))
    (B.weight_nonneg i)
  have he : B.delta i = |excess R (h.idx i)| := by rw [Band.delta, h.radius, excess]
  rw [he, div_mul_eq_mul_div, le_div_iff₀ hg]
  linarith only [hw, h.weight i]

def radialCost (C γ : ℝ) := 8 / γ * C * (17 + C)

theorem LowBand.moments (h : LowBand B d R γ t C) (hC : 0 < C)
    (ht : 0 < t) (ht' : t < 1 / 32) (hg : 0 < γ) (hg' : γ < 1 / 4) :
    Moments B (radialCost C γ) t := by
  have hw := h.control ht hg hg'
  have hd (i : Fin B.size) : 0 ≤ B.delta i := abs_nonneg _
  have hzero (i : Fin B.size) : B.weight i ≤ 8 / γ / t * (R ^ d)⁻¹ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ ht]
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hd i))
      (B.weight_nonneg i)).trans (hw i)
  have hlin (r : ℝ) (hr : t ≤ r) (i : Fin B.size) (hi : r < B.delta i) :
      B.weight i ≤ 8 / γ / t * (t / r) * (R ^ d)⁻¹ := by
    have hr0 := ht.trans_le hr
    rw [show 8 / γ / t * (t / r) = 8 / γ / r by field_simp, div_mul_eq_mul_div,
      le_div_iff₀ hr0]
    exact (mul_le_mul_of_nonneg_left (by linarith : r ≤ t + B.delta i)
      (B.weight_nonneg i)).trans (hw i)
  have htotal : (∑ i, B.weight i * (t + B.delta i)) ≤ 8 / γ * C := by
    refine (Finset.sum_le_sum (s := Finset.univ) fun i _ => hw i).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left h.total (by positivity)
  constructor
  · have he (i : Fin B.size) : B.weight i * (B.radius i ^ 2 - 1) ^ 2 ≤
        B.weight i * (t + B.delta i) * C := by
      rw [← sq_abs, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (B.weight_nonneg i)
      rw [sq]
      exact mul_le_mul (le_add_of_nonneg_left ht.le) (h.bounded i) (hd i) (by linarith [hd i])
    refine (Finset.sum_le_sum (s := Finset.univ) fun i _ => he i).trans ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul htotal (by linarith : C ≤ 17 + C) hC.le (by positivity)
  · obtain ⟨n,hlo,_,hlog⟩ := scales ht ht'
    let s := Finset.univ.filter fun i => B.delta i ≤ (4 : ℝ) ^ n * t
    let u := Finset.univ.filter fun i => ¬ B.delta i ≤ (4 : ℝ) ^ n * t
    have hnear := annuli false ht (show 0 ≤ 8 / γ / t by positivity)
      hC.le h.count hzero hlin n s (fun i hi => (Finset.mem_filter.mp hi).2)
    have hfar : ∑ i ∈ u, B.weight i ≤ 8 / γ * C := by
      apply le_trans _ htotal
      apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ u)
        (fun i _ _ => mul_nonneg (B.weight_nonneg i) (add_nonneg ht.le (hd i))))
      apply Finset.sum_le_sum
      intro i hi
      have hh := lt_of_not_ge (Finset.mem_filter.mp hi).2
      exact le_mul_of_one_le_right (B.weight_nonneg i) (by linarith)
    have hlog1 : 1 ≤ Real.log (2 / t) :=
      (Real.le_log_iff_exp_le (by positivity)).mpr
        (Real.exp_one_lt_three.le.trans ((le_div_iff₀ ht).mpr (by linarith)))
    simp only [Bool.false_eq_true, ite_false] at hnear
    rw [show 8 / γ / t * C * t = 8 / γ * C by field_simp] at hnear
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i => B.delta i ≤ (4 : ℝ) ^ n * t)]
    refine (add_le_add hnear hfar).trans ?_
    unfold radialCost
    have hp : 0 ≤ 8 / γ * C := by positivity
    linarith only [mul_le_mul_of_nonneg_left hlog hp, mul_le_mul_of_nonneg_left hlog1 hp,
      mul_nonneg (mul_nonneg hp hC.le) (zero_le_one.trans hlog1)]

end Packing.Filler
