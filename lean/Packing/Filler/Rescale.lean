-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Enlarge the §2 shell by a fixed factor at all energies, including the large-scale end.
module
public import Packing.Core
public import Packing.Filler.Lattice
public import Packing.Filler.Angular

@[expose] public noncomputable section
open MeasureTheory Set
namespace Packing.Filler

open Metric

namespace Comparison

variable {d : ℕ} {t s Q C : ℝ}

def distanceFactor (d : ℕ) (r : ℝ) := if d = 2 then Real.sqrt r else r

theorem factor_mono (d : ℕ) {a b : ℝ} (hab : a ≤ b) :
    distanceFactor d a ≤ distanceFactor d b := by
  unfold distanceFactor
  split
  · exact Real.sqrt_le_sqrt hab
  · exact hab

theorem factor_far (d : ℕ) {x : ℝ} (hx : 1 ≤ x) : distanceFactor d x ≤ x ^ 2 := by
  have h : x ≤ x ^ 2 := by nlinarith
  unfold distanceFactor
  split
  · exact (Real.sqrt_le_iff.mpr ⟨by linarith, h⟩).trans h
  · exact h

theorem log_ge (ht : 0 < t) (ht' : t < 1 / 32) :
    1 ≤ Real.log (Real.exp 1 / t) := by
  rw [Real.le_log_iff_exp_le (by positivity)]
  exact le_div_self (Real.exp_pos _).le ht (by linarith)

theorem psi_ge (d : ℕ) (ht : 0 < t) (ht' : t < 1 / 32) :
    t ≤ psi d t := by
  unfold psi
  split
  · exact (Real.le_sqrt ht.le ht.le).mpr (by nlinarith)
  · exact le_mul_of_one_le_right ht.le (log_ge ht ht')

theorem psi_scale (d : ℕ) (ht : 0 < t) (hQ : 1 ≤ Q) :
    psi d (Q * t) ≤ Q * psi d t := by
  have hQ0 : 0 < Q := by linarith
  unfold psi
  split
  · rw [Real.sqrt_mul hQ0.le]
    have h := Real.sqrt_le_iff.mpr (show 0 ≤ Q ∧ Q ≤ Q ^ 2 by constructor <;> nlinarith)
    exact mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg _)
  · rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Real.log_le_log (by positivity) (div_le_div_of_nonneg_left
      (Real.exp_pos _).le ht (le_mul_of_one_le_left ht.le hQ))

/-- Only the usual continuous shell in §2 at the original range of scales
is required. These are the trivial, uniform and small-shift bounds. -/
def Section2 (d : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → t < 1 / 32 → ∀ ξ : X d,
    J t ξ ≤ C * t ∧ ‖ξ‖ ^ 2 * J t ξ ≤ C * t * psi d t ∧
    (0 < ‖ξ‖ → ‖ξ‖ ≤ 4 → J t ξ ≤ C * t *
      (if d = 2 then Real.sqrt (t / ‖ξ‖) else t / ‖ξ‖ * Real.log (Real.exp 1 / t)))

theorem J_pos (hs : 0 < s) (ξ : X d) : 0 ≤ J s ξ :=
  integral_nonneg fun _ => by unfold kernel; positivity

theorem factor_near (hC : 0 < C) (ht : 0 < t) (ht' : t < 1 / 32) (ξ : X d)
    (hsup : ‖ξ‖ ^ 2 * J t ξ ≤ C * t * psi d t)
    (hnear : 0 < ‖ξ‖ → ‖ξ‖ ≤ 4 → J t ξ ≤ C * t *
      (if d = 2 then Real.sqrt (t / ‖ξ‖) else t / ‖ξ‖ * Real.log (Real.exp 1 / t))) :
    distanceFactor d ‖ξ‖ * J t ξ ≤ C * t * psi d t := by
  rcases le_or_gt 1 ‖ξ‖ with hh|hh
  · exact (mul_le_mul_of_nonneg_right (factor_far d hh) (J_pos ht ξ)).trans hsup
  rcases (norm_nonneg ξ).eq_or_lt with he|he
  · have hv := ht.trans_le (psi_ge d ht ht')
    simp only [← he, distanceFactor, Real.sqrt_zero, ite_self, zero_mul]
    positivity
  have hj := hnear he (by linarith)
  have hfac : 0 ≤ distanceFactor d ‖ξ‖ := by unfold distanceFactor; split <;> positivity
  apply (mul_le_mul_of_nonneg_left hj hfac).trans_eq
  unfold distanceFactor psi
  split
  · rw [Real.sqrt_div ht.le]
    field_simp
  · field_simp

def coarse (d : ℕ) (Q : ℝ) :=
  (6 + 18 * Q) * vol (closedBall (0 : X d) (1 + 8 * Q))

private theorem coarse_bound (hs : 0 < s) (hsQ : s ≤ Q) (ξ : X d) :
    (1 + ‖ξ‖ ^ 2) * J s ξ ≤ coarse d Q := by
  have hQ := hs.trans_le hsQ
  let U := closedBall (0 : X d) (1 + 8 * Q)
  have hh : band d s ⊆ U := by
    intro p hp
    rw [show U = closedBall (0 : X d) (1 + 8 * Q) from rfl, mem_closedBall, dist_zero_right]
    nlinarith [hp.2]
  have hu : volume U ≠ ⊤ := measure_closedBall_lt_top.ne
  have hm : MeasurableSet (band d s) := by
    have hc : IsClosed (band d s) :=
      (isClosed_le continuous_const
      (show Continuous (fun p : X d => ‖p‖ ^ 2) by fun_prop)).inter
      (isClosed_le (show Continuous (fun p : X d => ‖p‖ ^ 2) by fun_prop) continuous_const)
    exact hc.measurableSet
  unfold J
  rw [← integral_const_mul]
  have h1 (p : X d) (hp : p ∈ band d s) :
      (1 + ‖ξ‖ ^ 2) * kernel s ξ p ≤ 6 + 18 * Q := by
    have hξ : ‖ξ‖ ≤ ‖p‖ + ‖p - ξ‖ := by
      simpa using (norm_add_le p (ξ - p)).trans_eq (by rw [norm_sub_rev (ξ) p])
    have hδ : ‖p - ξ‖ ^ 2 ≤ 1 + |‖p - ξ‖ ^ 2 - 1| := by
      linarith [le_abs_self (‖p - ξ‖ ^ 2 - 1)]
    have hn : ‖ξ‖ ^ 2 ≤ 2 * ‖p‖ ^ 2 + 2 * ‖p - ξ‖ ^ 2 := by
      nlinarith [sq_le_sq₀ (norm_nonneg ξ) (by positivity : 0 ≤ ‖p‖ + ‖p - ξ‖)
        |>.mpr hξ, sq_nonneg (‖p‖ - ‖p - ξ‖)]
    rw [kernel, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    have hr : 2 * |‖p - ξ‖ ^ 2 - 1| ≤
        (6 + 18 * Q) * (|‖p - ξ‖ ^ 2 - 1| / s) := by
      rw [← mul_div_assoc, le_div_iff₀ hs]
      nlinarith [mul_le_mul_of_nonneg_right (by linarith : 2 * s ≤ 6 + 18 * Q)
        (abs_nonneg (‖p - ξ‖ ^ 2 - 1))]
    linarith [hp.2]
  refine le_trans (setIntegral_mono_on ((kernel_int hs ξ).const_mul _)
    (integrableOn_const (measure_ne_top_of_subset hh hu)) hm h1) ?_
  rw [setIntegral_const, smul_eq_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left (measureReal_mono hh hu) (by positivity)

/-- The increased shell width only changes a dimensional constant once γ
has been chosen. For Qt ≥ 1/32, use the crude compact-ball estimate. -/
theorem enlarged (h : Section2 d) (hQ : 1 ≤ Q) :
    ∃ B : ℝ, 0 < B ∧ ∀ t : ℝ, 0 < t → t < 1 / 32 → ∀ ξ : X d,
      J (Q * t) ξ ≤ B * t ∧ ‖ξ‖ ^ 2 * J (Q * t) ξ ≤ B * t * psi d t ∧
      distanceFactor d ‖ξ‖ * J (Q * t) ξ ≤ B * t * psi d t := by
  obtain ⟨C, hC, h⟩ := h
  let B := C * Q ^ 2 + coarse d Q * (32 * Q) ^ 2
  have hp : 0 < Q := by linarith
  have hco : 0 ≤ coarse d Q := mul_nonneg (by positivity) ENNReal.toReal_nonneg
  have hb : C * Q ^ 2 ≤ B := le_add_of_nonneg_right (by positivity)
  have hb0 : 0 < B := lt_of_lt_of_le (by positivity) hb
  refine ⟨B, hb0, ?_⟩
  intro t ht ht' ξ
  have hψ := psi_ge d ht ht'
  have hψ' := ht.trans_le hψ
  have hj := J_pos (mul_pos hp ht) ξ
  by_cases hs : Q * t < 1 / 32
  · obtain ⟨h0,h1,h2⟩ := h _ (mul_pos hp ht) hs ξ
    have hscale : C * (Q * t) * psi d (Q * t) ≤ B * t * psi d t := by
      apply (mul_le_mul_of_nonneg_left (psi_scale d ht hQ) (mul_pos hC (mul_pos hp ht)).le).trans
      linarith only [mul_le_mul_of_nonneg_right hb (mul_nonneg ht.le hψ'.le)]
    have h3 : C * Q ≤ B := (mul_le_mul_of_nonneg_left
      (by nlinarith : Q ≤ Q ^ 2) hC.le).trans hb
    refine ⟨h0.trans ?_, h1.trans hscale,
      (factor_near hC (mul_pos hp ht) hs ξ h1 h2).trans hscale⟩
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h3 ht.le
  have hlarge : 1 ≤ (32 * Q * t) ^ 2 := by
    exact one_le_pow₀ (by linarith)
  have hb' : coarse d Q * (32 * Q) ^ 2 ≤ B := le_add_of_nonneg_left (by positivity)
  have hcost : coarse d Q ≤ B * t * t := by
    linarith only [mul_le_mul_of_nonneg_left hlarge hco, mul_le_mul_of_nonneg_right hb' (sq_nonneg t)]
  have hf : (1 + ‖ξ‖ ^ 2) * J (Q * t) ξ ≤ B * t * t :=
    (coarse_bound (mul_pos hp ht) (mul_le_of_le_one_right hp.le (by linarith)) ξ).trans hcost
  have h0 := mul_le_mul_of_nonneg_right (show ‖ξ‖ ^ 2 ≤ 1 + ‖ξ‖ ^ 2 by linarith) hj
  have h1 := (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg ‖ξ‖)) hj :
    1 * J (Q * t) ξ ≤ _)
  rw [one_mul] at h1
  have hmt := (mul_pos hb0 ht).le
  have hbig := hf.trans (mul_le_mul_of_nonneg_left hψ hmt)
  refine ⟨h1.trans (hf.trans (mul_le_of_le_one_right hmt (by linarith))), h0.trans hbig, ?_⟩
  rcases le_total 1 ‖ξ‖ with he|he
  · exact (mul_le_mul_of_nonneg_right (factor_far d he) hj).trans (h0.trans hbig)
  have hx : distanceFactor d ‖ξ‖ ≤ 1 := by
    simpa [distanceFactor] using factor_mono d he
  exact (mul_le_of_le_one_left hj hx).trans (h1.trans hbig)

theorem discrete (h : Section2 d) : Section2Angular d := by
  intro γ hg _
  let Q := 1 + 64 / γ ^ 2
  have hQ : 1 ≤ Q := le_add_of_nonneg_right (by positivity)
  obtain ⟨B, hB, he⟩ := enlarged h hQ
  let c := 5 / ballCost d 1
  have hc : 0 < c := div_pos (by norm_num) (ballCost_pos d one_pos)
  refine ⟨c * B, mul_pos hc hB, ?_⟩
  intro t ht ht'
  refine ⟨1 / t, ?_⟩
  intro R hR hR' E hE
  have hu (l) := compare ht ht' hg (show Q = 1 + 64 / γ ^ 2 from rfl) hE hR l
  have hr : 0 ≤ c * R ^ d := by positivity
  have hlog := log_ge ht ht'
  have hlog' := zero_lt_one.trans_le hlog
  constructor
  · intro l
    refine (mul_le_mul_of_nonneg_left (hu l) (sq_nonneg _)).trans ?_
    have h1 := (he t ht ht' (frequency R l)).2.1
    change ‖frequency R l‖ ^ 2 * (c * J (Q * t) _ * R ^ d) ≤ _
    linarith only [mul_le_mul_of_nonneg_right h1 hr]
  · intro l
    apply (hu l).trans
    have h1 := (he t ht ht' (frequency R l)).1
    have hp : c * B * t ≤ profile d (c * B) t := by
      unfold profile
      split
      · exact le_rfl
      · exact le_mul_of_one_le_right (by positivity) hlog
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact (mul_le_mul_of_nonneg_left h1 hc.le).trans (by rw [← mul_assoc]; exact hp)
  · intro r hrt l hl
    have hr0 := ht.trans_le hrt
    have hdis : 0 < distanceFactor d r := by unfold distanceFactor; split <;> positivity
    have h1 := (mul_le_mul_of_nonneg_right (factor_mono d hl.le)
      (J_pos (ht.trans_le (le_mul_of_one_le_left ht.le hQ)) (frequency R l))).trans
      (he t ht ht' _).2.2
    have h2 : profile d (c * B) t *
        (if d = 2 then Real.sqrt (t / r) else t / r) =
        (c * B * t * psi d t) / distanceFactor d r := by
      unfold profile psi distanceFactor
      split
      · rw [Real.sqrt_div ht.le]
        ring
      · ring
    rw [h2]
    refine (hu l).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    rw [le_div_iff₀ hdis]
    change c * J (Q * t) _ * _ ≤ _
    linarith only [mul_le_mul_of_nonneg_left h1 hc.le]

end Comparison

end Packing.Filler
