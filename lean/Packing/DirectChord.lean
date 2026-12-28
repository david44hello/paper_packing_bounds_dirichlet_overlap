-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Packing.Direct

@[expose] public noncomputable section
open MeasureTheory Bornology Filter Set Topology
open scoped Function
namespace Packing

open scoped Pointwise
namespace Secant
variable {d : ℕ} {C : ℝ}

theorem chord_pack (hd : 2 ≤ d) (h : Means d)
    (hC : 0 < C) (hnest : Shell.ChordBound d C) : ChordPacking d := by
  have hL := L_pos d
  obtain ⟨δ,hδ,hδ',hp⟩ := small_parameter d C (L d / 4) hC (by positivity)
  refine ⟨δ/4,by positivity,?_⟩
  intro U ho hb hn ρ hρ k hk e he
  have hV := vol_pos ho hb hn
  have hM : 0 ≤ chordArg U k e :=
    div_nonneg (mul_nonneg hk.le (chord_nonneg _ _)) hV.le
  let t := δ*chordGain d (chordArg U k e)
  have hg := (gain_ranges d hM).2
  have ht : 0 < t := mul_pos hδ hg.1
  have ht' : t < 1/32 := (mul_le_of_le_one_right hδ.le hg.2).trans_lt hδ'
  rw [show δ/4*chordGain d (chordArg U k e) = t/4 by unfold t; ring]
  refine cube_limit (K := 3 * cost d (1-t)/t) hd ho hb hn hk hρ ?_
  intro R hr m P hf hpair
  have h1 : 1 ≤ d := by omega
  have hsb := cube_bounded d R
  have hvol := (hf.bound ho hsb hpair).trans_eq (cube_vol d hr)
  let F := dilate k (⋃ i, P i)
  have hsub : F ⊆ cube d (k*R) := by
    rw [← cube_dilate d hk]
    exact image_mono (iUnion_subset fun i => (hf i).1)
  obtain ⟨u,hp',hch⟩ := (hf.fields hd (@torsion_dilate d h1) (Motion.torsion d)
    (@chord_dilate d) ho hb hsb hpair hk e he).2
  have hh := (hf.count_le (@count_dilate d h1) (Motion.count d) (sum_N_disjoint h1)
    ho hb hsb hpair hk).trans (hnest hp' (cube_open d _) (cube_bounded d _) hsub ht ht')
  have hmean := count_and_mean hd h (cube_open d _) (cube_bounded d _)
    (cube_nonempty d (mul_pos hk hr)) ht ht'
  rw [cube_vol d (mul_pos hk hr)] at hmean
  have hc : C*chordRate d t*chords (fun i => dilate k (P i)) u ≤ L d/4*(k*R)^d := by
    rw [hch]
    refine scale_cost (n := 1) hV hk hvol (by positivity) ?_
    simpa only [t,pow_one,chordArg] using (hp _ hM).2
  refine hh.trans ?_
  linarith only [hmean, mul_le_mul_of_nonneg_left hc ht.le]

end Secant

theorem theorem_4_1 {d : ℕ} (hd : 2 ≤ d) (h : Secant.Means d)
    (fields : ∃ C : ℝ, 0 < C ∧ Shell.ChordFieldInputs d C) : Fourth d := by
  obtain ⟨C,hC,hn⟩ := Shell.exists_chord_bound_of_fields hd fields
  exact ⟨⟨C,hC,hn⟩, Secant.chord_pack hd h hC hn⟩

end Packing
