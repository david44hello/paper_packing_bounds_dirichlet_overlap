-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Pass from continuous shells to finite lattice sums by integrating over disjoint frequency balls.
module
public import Packing.Core
public import Packing.Filler.Rows
public import Packing.Filler.Support

@[expose] public noncomputable section
open MeasureTheory Set
namespace Packing.Filler

open Metric
open scoped Function

namespace Comparison

variable {d : ℕ} {R t γ Q : ℝ} {E : Finset (Lattice d)}

/-- The ordinary continuous shell and reciprocal weight in §2. -/
def band (d : ℕ) (s : ℝ) : Set (X d) := {q | 1 - 5*s ≤ ‖q‖^2 ∧ ‖q‖^2 ≤ 1 + 8*s}
def kernel (s : ℝ) (ξ p : X d) := (1 + |‖p - ξ‖ ^ 2 - 1| / s)⁻¹
def J (s : ℝ) (ξ : X d) := ∫ p in band d s, kernel s ξ p

theorem kernel_int {s : ℝ} (hs : 0 < s) (ξ : X d) :
    IntegrableOn (kernel s ξ) (band d s) := by
  have hcont : Continuous (kernel s ξ) :=
    (show Continuous (fun p => 1 + |‖p - ξ‖ ^ 2 - 1| / s) by fun_prop).inv₀
      (fun _ => by positivity)
  have hb : IsClosed (band d s) :=
    (isClosed_le continuous_const
      (show Continuous (fun p : X d => ‖p‖ ^ 2) by fun_prop)).inter
      (isClosed_le (show Continuous (fun p : X d => ‖p‖ ^ 2) by fun_prop) continuous_const)
  have hc : IsCompact (band d s) := by
    apply (isCompact_closedBall (0 : X d) (1 + 8 * s)).of_isClosed_subset hb
    intro p hp
    rw [mem_closedBall, dist_zero_right]
    nlinarith [hp.2]
  exact hcont.continuousOn.integrableOn_compact hc

theorem separated (hR : 0 < R) :
    Pairwise (Disjoint on (fun p : Lattice d => ball (frequency R p) R⁻¹)) := by
  intro p q hpq
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hpq
  have ha : (1 : ℝ) ≤ |(p i : ℝ) - q i| := by
    exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hi)
  apply ball_disjoint_ball
  rw [dist_eq_norm]
  apply le_trans _ (PiLp.norm_apply_le (frequency R p - frequency R q) i)
  change R⁻¹ + R⁻¹ ≤ ‖2 * Real.pi * (p i : ℝ) / R - 2 * Real.pi * (q i : ℝ) / R‖
  rw [Real.norm_eq_abs, ← sub_div, ← mul_sub, abs_div, abs_mul, abs_of_pos hR,
    abs_of_pos (show 0 < 2 * Real.pi by positivity)]
  field_simp
  nlinarith [Real.pi_gt_three]

private theorem shift_bound {x y : X d} (ht : 0 < t) (ht' : t < 1 / 32)
    (h : dist x y ≤ t) :
    |‖x‖ ^ 2 - 1| ≤ 4 * (t + |‖y‖ ^ 2 - 1|) := by
  have hn := (abs_norm_sub_norm_le x y).trans (by simpa [dist_eq_norm] using h :
    ‖x - y‖ ≤ t)
  have h1 : ‖x‖ + ‖y‖ ≤ 4 + |‖y‖ ^ 2 - 1| := by
    nlinarith [le_abs_self (‖y‖ ^ 2 - 1), le_abs_self (‖x‖ - ‖y‖),
      sq_nonneg (‖y‖ - 1)]
  have h2 := mul_le_mul hn h1 (add_nonneg (norm_nonneg _) (norm_nonneg _)) ht.le
  have h3 : |‖x‖ ^ 2 - 1| ≤ |‖x‖ - ‖y‖| * (‖x‖ + ‖y‖) + |‖y‖ ^ 2 - 1| := by
    rw [show ‖x‖ ^ 2 - 1 = (‖x‖ - ‖y‖) * (‖x‖ + ‖y‖) + (‖y‖ ^ 2 - 1) by ring]
    exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_of_nonneg (by positivity :
      0 ≤ ‖x‖ + ‖y‖)])
  nlinarith [mul_le_mul_of_nonneg_right (by linarith : t ≤ 1) (abs_nonneg (‖y‖ ^ 2 - 1))]

theorem compare (ht : 0 < t) (ht' : t < 1 / 32) (hg : 0 < γ)
    (hQ : Q = 1 + 64 / γ ^ 2) (he : Wide R γ t E)
    (hR : 1 / t ≤ R) (l : Lattice d) :
    angularSum R t E l ≤ (5 / ballCost d 1) * J (Q * t) (frequency R l) * R ^ d := by
  have hR' : 0 < R := (by positivity : 0 < 1 / t).trans_le hR
  have hsize : R⁻¹ ≤ t := by rw [← one_div, div_le_iff₀ hR']; linarith [(div_le_iff₀ ht).mp hR]
  have hQ1 : 1 ≤ Q := by rw [hQ]; exact le_add_of_nonneg_right (by positivity)
  have hqt : t ≤ Q * t := le_mul_of_one_le_left ht.le hQ1
  let U := fun p : Lattice d => ball (frequency R p) R⁻¹
  have hU (p) (hp : p ∈ E) : U p ⊆ band d (Q * t) := by
    intro x hx
    have hy : |‖frequency R p‖ ^ 2 - 1| ≤ (64 / γ ^ 2) * t := by
      rw [div_mul_eq_mul_div, le_div_iff₀' (by positivity)]
      exact (he p).mp hp
    have hh := shift_bound ht ht' ((mem_ball.mp hx).le.trans hsize)
    rw [hQ]
    constructor <;> linarith [abs_le.mp hh |>.1, abs_le.mp hh |>.2]
  let f := kernel (Q * t) (frequency R l)
  have hI : IntegrableOn f (band d (Q * t)) := kernel_int (ht.trans_le hqt) _
  have hloc (p) (hp : p ∈ E) :
      R⁻¹ ^ d * ballCost d 1 * (invWeight R t (p - l) / 5) ≤ ∫ x in U p, f x := by
    have heq : volume.real (U p) = R⁻¹ ^ d * ballCost d 1 := by
      simpa only [mul_one, U, vol, measureReal_def] using ball_scale (frequency R p) (inv_pos.mpr hR') 1
    rw [← heq, ← smul_eq_mul, ← setIntegral_const]
    refine setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne)
      (hI.mono_set (hU p hp)) measurableSet_ball ?_
    intro x hx
    have hdiff : frequency R (p - l) = frequency R p - frequency R l := by
      ext i
      simp [frequency]
      ring
    have hh := shift_bound ht ht' (x := x - frequency R l)
      (y := frequency R p - frequency R l)
      (by rw [dist_sub_right]; exact (mem_ball.mp hx).le.trans hsize)
    unfold f invWeight kernel excess
    rw [hdiff, div_eq_mul_inv _ 5, ← mul_inv, inv_le_inv₀ (by positivity) (by positivity)]
    have hh' := div_le_div_of_nonneg_left
      (abs_nonneg (‖x - frequency R l‖ ^ 2 - 1)) ht hqt
    refine (add_le_add le_rfl hh').trans ?_
    field_simp
    linarith [abs_nonneg (‖frequency R p - frequency R l‖ ^ 2 - 1)]
  have hbi := integral_biUnion_finset (f := f) (μ := volume) (s := U) E
    (fun _ _ => measurableSet_ball) (fun _ _ _ _ hij => separated hR' hij)
    (fun p hp => hI.mono_set (hU p hp))
  have hn : ∀ x, 0 ≤ f x := fun x => by unfold f kernel; positivity
  have htot : (∫ x in ⋃ i ∈ E, U i, f x) ≤ J (Q * t) (frequency R l) :=
    setIntegral_mono_set hI (Filter.Eventually.of_forall hn)
      (Filter.Eventually.of_forall (iUnion₂_subset hU))
  rw [hbi] at htot
  have hsum := (Finset.sum_le_sum hloc).trans htot
  rw [← Finset.mul_sum, ← Finset.sum_div] at hsum
  have hcost := ballCost_pos d (one_pos : (0 : ℝ) < 1)
  unfold angularSum
  rw [inv_pow] at hsum
  field_simp at hsum ⊢
  linarith

end Comparison

end Packing.Filler
