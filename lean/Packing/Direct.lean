-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Packing.Enclosing
public import Packing.Shell
public import Packing.Extraction

@[expose] public noncomputable section
open MeasureTheory Bornology Filter Set Topology
open scoped Function
namespace Packing

namespace Secant

variable {d m : ℕ} {U : Set (X d)} {k ρ C : ℝ}

/-- The torsion packing estimate with only the order-one resolvent comparison as input. -/
theorem pack (hd : 2 ≤ d) (h : Means d)
    (hC : 0 < C) (hnest : Shell.TorsionBound d C) : TorsionPacking d := by
  have hL := L_pos d
  obtain ⟨δ,hδ,hδ',hp⟩ := small_parameter d C (L d / 4) hC (by positivity)
  refine ⟨δ/4,by positivity,?_⟩
  intro U ho hb hn ρ hρ k hk
  have hV := vol_pos ho hb hn
  have hM : 0 ≤ torsionArg U k :=
    div_nonneg (mul_nonneg (sq_nonneg _) (torsion_nonneg _)) hV.le
  let t := δ*gain d (torsionArg U k)
  have hg := (gain_ranges d hM).1
  have ht : 0 < t := mul_pos hδ hg.1
  have ht' : t < 1/32 := (mul_le_of_le_one_right hδ.le hg.2).trans_lt hδ'
  rw [show δ/4*gain d (torsionArg U k) = t/4 by unfold t; ring]
  refine cube_limit (K := 3 * cost d (1-t)/t) hd ho hb hn hk hρ ?_
  intro R hr m P hf hpair
  have h1 : 1 ≤ d := by omega
  have hsb := cube_bounded d R
  have hvol := (hf.bound ho hsb hpair).trans_eq (cube_vol d hr)
  let F := dilate k (⋃ i, P i)
  have hsub : F ⊆ cube d (k*R) := by
    rw [← cube_dilate d hk]
    exact image_mono (iUnion_subset fun i => (hf i).1)
  have hFo : IsOpen F := (isOpen_iUnion (hf.opens ho)).smul₀ hk.ne'
  have hFb := (cube_bounded d _).subset hsub
  let e : X d := EuclideanSpace.single ⟨0,by omega⟩ 1
  have he : ‖e‖ = 1 := by simp [e]
  have htor := (hf.fields hd (@torsion_dilate d h1) (Motion.torsion d)
    (@chord_dilate d) ho hb hsb hpair hk e he).1
  have hh := (hf.count_le (@count_dilate d h1) (Motion.count d) (sum_N_disjoint h1)
    ho hb hsb hpair hk).trans (hnest hFo hFb (cube_open d _) (cube_bounded d _) hsub ht ht')
  have hmean := count_and_mean hd h (cube_open d _) (cube_bounded d _)
    (cube_nonempty d (mul_pos hk hr)) ht ht'
  rw [cube_vol d (mul_pos hk hr)] at hmean
  have hc : C*psi d t*torsion F ≤ L d/4*(k*R)^d := by
    refine (mul_le_mul_of_nonneg_left htor (mul_nonneg hC.le (psi_nonneg d ht ht'))).trans ?_
    exact scale_cost (n := 2) hV hk hvol (by positivity) (hp _ hM).1
  refine hh.trans ?_
  linarith only [hmean, mul_le_mul_of_nonneg_left hc ht.le]

end Secant

/-- Theorem 2.1, both estimates. The order-one comparison is from the paper on Riesz means, version 2 Thm 3.2. -/
theorem theorem_2_1 {d : ℕ} (hd : 2 ≤ d) (h : Secant.Means d) : First d := by
  obtain ⟨C,hC,hn⟩ := Shell.exists_torsion_bound hd
  exact ⟨⟨C,hC,hn⟩, Secant.pack hd h hC hn⟩

/-- Corollary 7.3, using the three external Gaussian facts of Theorem 7.1. -/
theorem container_of_gaussian {d : ℕ} (hd : 2 ≤ d) {g : ℝ → ℝ}
    (fk : Extraction.StandardFK d g) (profile : Extraction.Profile g)
    (pair : Extraction.Complementary g) : Container d :=
  corollary_7_3 hd (Shell.exists_torsion_bound hd) (Extraction.theorem_7_1 hd fk profile pair)

end Packing
