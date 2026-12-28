-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Section 3. Continuous double shell estimate for the dyadic sum.
module
public import Packing.Core
public import Packing.Shell.Geometry
public import Packing.Shell.Angular
public import Packing.Stability.Angular

@[expose] public noncomputable section
open MeasureTheory Set Metric
namespace Packing.DoubleShell
open Stability Stability.Dyadic Stability.Radial Shell

variable {d : ℕ} {u v A B : ℝ}

theorem intersectionCost_pos (d : ℕ) (hu : 0 < u) (hv : 0 < v) :
    0 < intersectionCost d u v := by
  unfold intersectionCost
  split <;> positivity

theorem shellVolume_mono (h : ShellVolume d A) (hle : A ≤ B) : ShellVolume d B := by
  intro y u hu v hv
  exact (h y u hu v hv).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hle (unitVol_pos d).le) (intersectionCost_pos d hu.1 hv.1).le)

private theorem swap_volume (y : X d) (u v : ℝ) :
    vol (thickIntersection y u v) = vol (thickIntersection (-y) v u) := by
  have he : thickIntersection y u v =
      (fun x => x + -y) ⁻¹' thickIntersection (-y) v u := by
    ext x
    simp only [mem_preimage, thickIntersection, mem_ofPred_eq, ← sub_eq_add_neg,
      sub_neg_eq_add, sub_add_cancel, and_comm]
  rw [he, vol, vol, measure_preimage_add_right]

private theorem in_ball {x : X d} (hu : u < 1) (hx : deviation x < 3*u) :
    ‖x‖ < 2 := by
  have h : ‖x‖^2 - 1 < 3*u := (abs_lt.mp hx).2
  nlinarith [norm_nonneg x]

private theorem shift_le {y : X d} (hu : u < 1) (hv : v < 1)
    (hne : (thickIntersection y u v).Nonempty) : ‖y‖ ≤ 4 := by
  obtain ⟨x, hx⟩ := hne
  have h := norm_sub_le x (x-y)
  rw [sub_sub_cancel] at h
  linarith [in_ball hu hx.1, in_ball hv hx.2]

/-- The square of the displacement absorbs both singularities in the slice bound.
In the planar case, squaring leaves a third power of the displacement. -/
private theorem weighted_section (d : ℕ) {s : ℝ} (hs : 0 < s) (hs' : s ≤ 4)
    (hv : 0 < v) : s^2 * sectionFactor d (3*v/s) ≤ 16 * sectionFactor d v := by
  unfold sectionFactor
  split
  · rw [← sq_le_sq₀ (by positivity) (by positivity), mul_pow, mul_pow,
      Real.sq_sqrt (by positivity), Real.sq_sqrt hv.le]
    calc
      _ = 3 * s^3 * v := by field_simp
      _ ≤ 16^2 * v := by
        apply mul_le_mul_of_nonneg_right _ hv.le
        linarith [pow_le_pow_left₀ hs.le hs' 3]
  calc
    _ = 3*s*v := by field_simp
    _ ≤ 16*v := mul_le_mul_of_nonneg_right (by linarith) hv.le

private theorem cost_bound (d : ℕ) (hu : 0 < u) (hv : 0 < v) (huv : u ≤ v) :
    u * sectionFactor d v ≤ 16 * intersectionCost d u v := by
  simp only [sectionFactor, intersectionCost, min_eq_left huv, max_eq_right huv]
  split
  · exact le_of_eq (by ring)
  nlinarith

/-- The narrower shell lies in the band of Lemma 2.2. The shifted shell
imposes the second restriction in the tube estimate from Lemma 2.3. -/
private theorem thin_bound (hd : 2 ≤ d) (hu : 0 < u) (hu' : u < 1/32)
    (huv : u ≤ v) {y : X d} (hy : 0 < ‖y‖) (hy' : ‖y‖ ≤ 4) :
    ‖y‖^2 * vol (thickIntersection y u v) ≤
      8 * angularConst d * intersectionCost d u v := by
  have hv := hu.trans_le huv
  have hsub : thickIntersection y u v ⊆ tube u y (3*v) := by
    intro x hx
    have h : |‖x‖^2 - 1| < 3*u := hx.1
    rw [abs_lt] at h
    exact ⟨⟨by linarith, by linarith⟩, hx.2.le⟩
  have hfin : volume (tube u y (3*v)) ≠ ⊤ :=
    measure_ne_top_of_subset (show tube u y (3*v) ⊆ Shell.band d u from inter_subset_left)
      (band_compact hu').measure_lt_top.ne
  have hvol : vol (thickIntersection y u v) ≤
      overlapConst d * u * sectionFactor d (3*v/‖y‖) :=
    (measureReal_mono hsub hfin).trans (tube_volume hd hu hu' hy (by linarith))
  have ha := overlapConst_pos d
  refine (mul_le_mul_of_nonneg_left hvol (sq_nonneg _)).trans ?_
  unfold angularConst
  linarith only [mul_le_mul_of_nonneg_left (weighted_section d hy hy' hv)
      (mul_pos ha hu).le, mul_le_mul_of_nonneg_left (cost_bound d hu hv huv) ha.le]

/-- When both widths are large, their cost is bounded away from zero
and the whole intersection fits in the ball of radius two. -/
private theorem wide_bound (hu : 1/32 ≤ u) (hu' : u < 1) (hv : v < 1) (huv : u ≤ v)
    {y : X d} (hy : ‖y‖ ≤ 4) :
    ‖y‖^2 * vol (thickIntersection y u v) ≤
      262144 * 2^d * unitVol d * intersectionCost d u v := by
  have hu0 : 0 < u := by linarith
  have hv0 := hu0.trans_le huv
  have hsec : v ≤ sectionFactor d v := by
    unfold sectionFactor
    split
    · nlinarith [Real.sq_sqrt hv0.le, Real.sqrt_nonneg v]
    exact le_rfl
  have hcost : 16 ≤ 262144 * intersectionCost d u v := by
    have h := mul_le_mul hu (hu.trans (huv.trans hsec)) (by norm_num) hu0.le
    linarith only [h, cost_bound d hu0 hv0 huv]
  have hsub : thickIntersection y u v ⊆ ball (0 : X d) 2 := by
    intro x hx
    rw [mem_ball, dist_zero_right]
    exact in_ball hu' hx.1
  have hvol : vol (thickIntersection y u v) ≤ 2^d * unitVol d := by
    rw [← vol_ball (0 : X d) (by norm_num : (0:ℝ) < 2)]
    exact measureReal_mono hsub measure_ball_lt_top.ne
  have hunit := unitVol_pos d
  have hnorm : ‖y‖^2 ≤ 16 := by nlinarith [norm_nonneg y]
  refine (mul_le_mul hnorm hvol (by unfold vol; positivity) (by norm_num)).trans ?_
  linarith only [mul_le_mul_of_nonneg_right hcost (show 0 ≤ 2^d * unitVol d by positivity)]

/-- The two constants come from the thin tube and the radius-two ball, respectively. -/
def shellConstant (d : ℕ) : ℝ :=
  max (8 * angularConst d / unitVol d) (262144 * 2^d)

theorem shellConstant_pos (d : ℕ) : 0 < shellConstant d :=
  lt_of_lt_of_le (by positivity : (0:ℝ) < 262144 * 2^d) (le_max_right _ _)

private theorem ordered (hd : 2 ≤ d) (y : X d) (hu : u ∈ Ioo (0:ℝ) 1)
    (hv : v ∈ Ioo (0:ℝ) 1) (huv : u ≤ v) :
    ‖y‖^2 * vol (thickIntersection y u v) ≤
      shellConstant d * unitVol d * intersectionCost d u v := by
  have hc := intersectionCost_pos d hu.1 hv.1
  have hunit := unitVol_pos d
  have hn := shellConstant_pos d
  rcases (thickIntersection y u v).eq_empty_or_nonempty with he|hne
  · rw [he, vol, measure_empty, ENNReal.toReal_zero, mul_zero]
    positivity
  have hy' := shift_le hu.2 hv.2 hne
  rcases (norm_nonneg y).eq_or_lt with he|hy
  · rw [← he, zero_pow (by decide : 2 ≠ 0), zero_mul]
    positivity
  rcases lt_or_ge u (1/32) with ht|ht
  · refine (thin_bound hd hu.1 ht huv hy hy').trans ?_
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hunit).mp (le_max_left _ _)) hc.le
  refine (wide_bound ht hu.2 hv.2 huv hy').trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _)
    hunit.le) hc.le

/-- Continuous double-shell bound in the proof of the packing paper §3, including d = 2. -/
theorem shellVolume (hd : 2 ≤ d) : ShellVolume d (shellConstant d) := by
  intro y u hu v hv
  rcases le_total u v with h|h
  · exact ordered hd y hu hv h
  have he : intersectionCost d u v = intersectionCost d v u := by
    rw [intersectionCost, intersectionCost, min_comm u v, max_comm u v, mul_comm u v]
  rw [he, swap_volume]
  simpa only [norm_neg] using ordered hd (-y) hv hu h

theorem exists_shellVolume (hd : 2 ≤ d) : ∃ A : ℝ, 0 < A ∧ ShellVolume d A :=
  ⟨shellConstant d, shellConstant_pos d, shellVolume hd⟩

/-- A common constant for the band count, far term and double shells,
also dominating any given lower bound for the trial estimate. -/
theorem exists_shellVolume_ge (hd : 2 ≤ d) (B : ℝ) :
    ∃ A : ℝ, 0 < A ∧ B ≤ A ∧ 1 + (Real.log 2)⁻¹ ≤ A ∧ farCost d ≤ A ∧ ShellVolume d A := by
  let K := max (shellConstant d) (max B (max (1 + (Real.log 2)⁻¹) (farCost d)))
  have hs : shellConstant d ≤ K := le_max_left _ _
  have hb : max B (max (1 + (Real.log 2)⁻¹) (farCost d)) ≤ K := le_max_right _ _
  obtain ⟨hb, ht⟩ := max_le_iff.mp hb
  exact ⟨K, (shellConstant_pos d).trans_le hs, hb, (max_le_iff.mp ht).1,
    (max_le_iff.mp ht).2, shellVolume_mono (shellVolume hd) hs⟩

end Packing.DoubleShell
