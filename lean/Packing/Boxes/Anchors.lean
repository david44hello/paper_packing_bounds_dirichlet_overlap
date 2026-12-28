-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Counting good and bad packet centers by disjoint balls in the section differences.
module
public import Packing.Core
public import Packing.Boxes.Plane
public import Packing.Boxes.Accumulation

@[expose] public noncomputable section
open MeasureTheory Set Bornology Filter
open scoped Pointwise ENNReal Topology
namespace Packing.Boxes
variable {m : ℕ} {U : Set (X (m+1))} {v b k : ℝ}

open Metric
open scoped RealInnerProductSpace symmDiff
variable {S S₀ : Set (X m)} {D : Sides m b} {w r : ℝ} {x : X m} {P : Finset (X m)}

def ballVol (m : ℕ) := vol (ball (0 : X m) 1)

lemma ballVol_pos (m : ℕ) : 0 < ballVol m :=
  ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' isBounded_ball.measure_lt_top.ne

lemma ball_vol (x : X m) (hr : 0 < r) : vol (ball x r) = r^m*ballVol m := by
  unfold vol
  rw [Measure.addHaar_ball_of_pos volume x hr, finrank_euclideanSpace_fin,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  rfl

lemma near_frontier (hx : x ∈ S) {p : X m} (hp : p ∉ S) (hd : dist x p < r) :
    x ∈ tube S r := by
  obtain ⟨y,hy,he⟩ := exists_mem_frontier_infDist_compl_eq_dist hx
    (fun h => hp (h.symm ▸ mem_univ _))
  exact ⟨y,hy,he ▸ (lt_of_le_of_lt (infDist_le_dist_of_mem (show p ∈ Sᶜ from hp)) hd)⟩

/-- An anchor center has a half-width interior ball and a nearby point of escape. -/
def Ready (S : Set (X m)) (w : ℝ) (x : X m) :=
  ball x (w/2) ⊆ S ∧ ∃ p ∉ S, dist x p < 3*w/4

lemma ball_gap (hs : Usable S) {p : X m} (hp : p ∉ S) (hr : 0 < r)
    (hd : dist x p + r ≤ w) :
    ∃ z, ball z r ⊆ ball x (w+r) \ S := by
  by_cases hn : S.Nonempty
  · obtain ⟨n,hn'⟩ := supporting hs hn hp
    refine ⟨x+w • n,?_⟩
    have hw : 0 < w := by linarith [dist_nonneg (x := x) (y := p)]
    intro y hy
    rw [mem_ball] at hy
    have hnorm : dist (x+w • n) x = w := by
      simp [dist_eq_norm,norm_smul,hn'.1,abs_of_pos hw]
    refine ⟨mem_ball.mpr (by linarith [dist_triangle y (x+w • n) x]), ?_⟩
    intro hym
    have h := inner_dist hn'.1 (x+w • n) y
    rw [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,hn'.1,dist_comm] at h
    linarith [inner_dist hn'.1 p x, hn'.2 y (subset_closure hym),dist_comm p x]
  · rw [not_nonempty_iff_eq_empty.mp hn,sdiff_empty]
    exact ⟨x,ball_subset_ball (by linarith [dist_nonneg (x := x) (y := p)])⟩

lemma bad_ball (h₀ : Usable S₀) (hs : Usable S) (hw : 12 ≤ w)
    (hx : Ready S₀ w x) (hbad : ¬ Good S w x) :
    ∃ z, ball z (w/16) ⊆ ball x w ∩ (S₀ ∆ S) := by
  by_cases h : ball x 1 ⊆ S
  · obtain ⟨p,hp,hd⟩ := hx.2
    obtain ⟨z,hz⟩ := ball_gap (x := x) (w := 7*w/8) h₀ hp (show 0 < w/16 by linarith) (by linarith)
    refine ⟨z, fun y hy => ?_⟩
    have hyx : y ∈ ball x w := ball_subset_ball (by linarith) (hz hy).1
    refine ⟨hyx,Or.inr ⟨?_,(hz hy).2⟩⟩
    by_contra hn
    have hd' : dist x y < w := by rw [dist_comm]; exact hyx
    obtain ⟨p,hp,hp'⟩ := near_frontier (h (mem_ball_self one_pos)) hn hd'
    exact hbad ⟨h,p,hp,hp'.le⟩
  · obtain ⟨p,hp,hp'⟩ := not_subset.mp h
    have hd : dist x p < 1 := by rw [dist_comm]; exact hp
    obtain ⟨z,hz⟩ := ball_gap (x := x) (w := w/4) hs hp' (show 0 < w/16 by linarith) (by linarith)
    exact ⟨z, fun y hy => ⟨ball_subset_ball (by linarith) (hz hy).1,
      Or.inl ⟨hx.1 (ball_subset_ball (by linarith) (hz hy).1),(hz hy).2⟩⟩⟩

lemma Spaced.pack (hP : Spaced w P) (hw : 0 < w) (hr : 0 < r)
    (hs : IsBounded S) (h : ∀ x ∈ P, ∃ z, ball z r ⊆ ball x w ∩ S) :
    (P.card:ℝ) * (r^m * ballVol m) ≤ vol S := by
  classical
  choose! z hz using h
  have hd : (P : Set (X m)).PairwiseDisjoint (fun x => ball (z x) r) := by
    intro x hx y hy hxy
    refine disjoint_left.mpr fun a ha ha' => ?_
    have h₁ : dist a x < w := (hz x hx ha).1
    have h₂ : dist a y < w := (hz y hy ha').1
    rw [dist_comm] at h₁
    linarith [hP hx hy hxy, dist_triangle x a y]
  apply (pack_le _ _ hd (fun _ _ => isOpen_ball.measurableSet)
    (fun _ _ => isBounded_ball) (a := r^m*ballVol m)
    (fun i _ => (ball_vol (z i) hr).ge)).trans
  exact vol_mono (iUnion₂_subset fun i hi _ hx => (hz i hi hx).2) hs

lemma Ready.pack (hw : 0 < w) (h₀ : Usable S₀) (hP : Spaced w P)
    (hr : ∀ x ∈ P, Ready S₀ w x) :
    (P.card : ℝ) * ((w/2)^m*ballVol m) ≤ vol S₀ :=
  hP.pack hw (by positivity) h₀.2.1 (fun x hx =>
    ⟨x,subset_inter (ball_subset_ball (by linarith)) (hr x hx).1⟩)

lemma ready_net (h₀ : Usable S₀) (hw : 0 < w) :
    ∃ P : Finset (X m), Spaced w P ∧ (∀ x ∈ P, Ready S₀ w x) ∧
      ∀ x, Ready S₀ w x → ∃ z ∈ P, dist x z < 3*w := by
  classical
  by_contra! hn
  have hh (n : ℕ) : ∃ P : Finset (X m), Spaced w P ∧
      (∀ x ∈ P, Ready S₀ w x) ∧ P.card = n := by
    induction n with
    | zero => exact ⟨∅,by simp [Spaced],by simp, rfl⟩
    | succ n ih =>
      obtain ⟨P,hP,hr,hcard⟩ := ih
      obtain ⟨x,hx,hx'⟩ := hn P hP hr
      have hnot : x ∉ P := by
        intro hxP
        have h := hx' x hxP
        rw [dist_self] at h
        linarith
      refine ⟨insert x P,?_,?_,by rw [Finset.card_insert_of_notMem hnot,hcard]⟩
      · intro u hu v hv huv
        simp only [Finset.mem_coe, Finset.mem_insert] at hu hv
        rcases hu with rfl|hu <;> rcases hv with rfl|hv
        · exact (huv rfl).elim
        · exact hx' _ hv
        · rw [dist_comm]; exact hx' _ hu
        · exact hP hu hv huv
      · intro u hu
        rcases Finset.mem_insert.mp hu with rfl|hu
        · exact hx
        · exact hr u hu
  have hpos := ballVol_pos m
  obtain ⟨n,hn⟩ := exists_nat_gt (vol S₀/((w/2)^m*ballVol m))
  obtain ⟨P,hP,hr,rfl⟩ := hh n
  exact (not_lt_of_ge (Ready.pack hw h₀ hP hr)) ((div_lt_iff₀ (by positivity)).mp hn)

lemma bad_count (hw : 12 ≤ w) (h₀ : Usable S₀)
    (hbig : v*D.size/2 ≤ vol S₀) (hP : Spaced w P) (hr : ∀ x ∈ P, Ready S₀ w x)
    (hs : Usable S) :
    ∃ J : Finset (X m), J ⊆ P ∧ Retained v D w S J ∧
      (P.card:ℝ)-J.card ≤ (2*16^m/ballVol m)/w^m * vol (S₀ ∆ S) := by
  classical
  have hw' : 0 < w := by linarith
  have hball := ballVol_pos m
  have hvol : 0 ≤ vol (S₀ ∆ S) := ENNReal.toReal_nonneg
  have hbd : IsBounded (S₀ ∆ S) :=
    (h₀.2.1.union hs.2.1).subset symmDiff_subset_union
  by_cases hl : v*D.size/4 ≤ vol S
  · let J := P.filter (Good S w)
    have hj : J ⊆ P := Finset.filter_subset _ _
    refine ⟨J,hj,⟨fun _ hx => (Finset.mem_filter.mp hx).2, Or.inr hl⟩,?_⟩
    have hd : Spaced w (P \ J) :=
      Set.Pairwise.mono (show (↑(P \ J) : Set (X m)) ⊆ P from Finset.sdiff_subset) hP
    have ht := hd.pack hw' (show 0 < w/16 by positivity) hbd (by
      intro x hx
      obtain ⟨h,h'⟩ := Finset.mem_sdiff.mp hx
      exact bad_ball h₀ hs hw (hr x h) (fun hg => h' (Finset.mem_filter.mpr ⟨h,hg⟩)))
    rw [← Finset.cast_card_sdiff hj]
    rw [div_pow] at ht
    field_simp at ht ⊢
    linarith [mul_nonneg (show (0:ℝ) ≤ 16^m by positivity) hvol]
  · refine ⟨∅, Finset.empty_subset _, ⟨by simp,Or.inl rfl⟩,?_⟩
    have hd : vol S₀ - vol S ≤ vol (S₀ ∆ S) := (le_abs_self _).trans
      (abs_measureReal_sub_le_measureReal_symmDiff' h₀.1.measurableSet.nullMeasurableSet
        hs.1.measurableSet.nullMeasurableSet h₀.2.1.measure_lt_top.ne hs.2.1.measure_lt_top.ne)
    have ht := hP.pack hw' (show 0 < w/16 by positivity) h₀.2.1 (fun x hx =>
      ⟨x,subset_inter (ball_subset_ball (by linarith))
        ((ball_subset_ball (by linarith)).trans (hr x hx).1)⟩)
    have h := ht.trans (show vol S₀ ≤ 2*vol (S₀ ∆ S) by linarith)
    rw [Finset.card_empty, Nat.cast_zero, sub_zero]
    rw [div_pow] at h
    field_simp at h ⊢
    linarith

lemma find_ready {u : X m} {n : ℕ} (hw : 0 < w) (hu : ‖u‖ ≤ w/4)
    (hx : ball x (w/2) ⊆ S) (hn : x+(n:ℝ) • u ∉ S) :
    ∃ j ∈ Finset.range n, Ready S w (x+(j:ℝ) • u) := by
  classical
  let f := fun i : ℕ => x+(i:ℝ) • u
  have hex : ∃ i, ¬ ball (f i) (w/2) ⊆ S :=
    ⟨n,fun h => hn (h (mem_ball_self (by positivity)))⟩
  have hle := Nat.find_min' hex (m := n) (fun h => hn (h (mem_ball_self (by positivity))))
  have hout := Nat.find_spec hex
  have hne : Nat.find hex ≠ 0 := by
    intro he
    rw [he] at hout
    exact hout (by simpa [f])
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hne
  have hprev := Nat.find_min hex (show j < Nat.find hex by omega)
  rw [hj] at hout
  obtain ⟨p,hp,hp'⟩ := not_subset.mp hout
  refine ⟨j, Finset.mem_range.mpr (by omega), not_not.mp hprev,p,hp',?_⟩
  have he : f (j+1) = f j + u := by simp [f,add_smul,add_assoc]
  have hdist : dist (f j) (f (j+1)) = ‖u‖ := by rw [he,dist_self_add_right]
  change dist (f j) p < _
  rw [mem_ball,dist_comm] at hp
  linarith [dist_triangle (f j) (f (j+1)) p]

lemma net_cover (hs : Usable S) (hf : Fits D S) (hw : 0 < w)
    (hnet : ∀ x, Ready S w x → ∃ z ∈ P, dist x z < 3*w)
    {n : ℕ} (hn : b < n*(w/4)) :
    vol S ≤ vol (tube S w) + n * ((P.card:ℝ) * ((3*w)^m*ballVol m)) := by
  obtain ⟨t,ht⟩ := hf
  obtain ⟨i,hi⟩ := D.least.1
  let u : X m := EuclideanSpace.single i (w/4)
  let B := ⋃ z ∈ P, ball z (3*w)
  let f := fun j : ℕ => shift B (-((j:ℝ) • u))
  have hB : IsBounded B := (isBounded_biUnion_finset _).mpr fun _ _ => isBounded_ball
  have hsub : S ⊆ tube S w ∪ ⋃ j ∈ Finset.range n, f j := by
    intro x hx
    by_cases h : x ∈ tube S w
    · exact Or.inl h
    have hball : ball x (w/2) ⊆ S := by
      intro y hy
      by_contra hy'
      have hd : dist x y < w/2 := by rw [dist_comm]; exact hy
      exact h (near_frontier hx hy' (lt_trans hd (by linarith)))
    have hfar : x + (n:ℝ) • u ∉ S := by
      intro hy
      have hle := (ht _ hy i).2
      simp [u,hi] at hle
      linarith [(ht x hx i).1]
    obtain ⟨j,hj,hj'⟩ := find_ready hw (by simp [u,abs_of_pos hw]) hball hfar
    obtain ⟨z,hz,hd⟩ := hnet _ hj'
    refine Or.inr (mem_iUnion₂.mpr ⟨j,hj,?_⟩)
    change x - -((j:ℝ) • u) ∈ B
    rw [sub_neg_eq_add]
    exact mem_iUnion₂.mpr ⟨z,hz,hd⟩
  have hbt : IsBounded (tube S w) := hs.2.1.thickening.subset (fun _ h => tube_thick h)
  have hbf : IsBounded (⋃ j ∈ Finset.range n, f j) :=
    (isBounded_biUnion_finset _).mpr fun _ _ => shift_bd hB _
  apply ((vol_mono hsub (hbt.union hbf)).trans (measureReal_union_le _ _)).trans
  apply add_le_add le_rfl
  apply (measureReal_biUnion_finset_le (Finset.range n) f).trans
  have hv : vol B ≤ (P.card:ℝ)*((3*w)^m*ballVol m) := by
    apply (measureReal_biUnion_finset_le P (fun z => ball z (3*w))).trans
    change (∑ z ∈ P, vol (ball z (3*w))) ≤ _
    simp [ball_vol _ (show 0 < 3*w by positivity)]
  change (∑ j ∈ Finset.range n, vol (f j)) ≤ _
  simp only [f,shift_vol,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg _)

lemma anchors (m : ℕ) (hv : 0 < v) :
    ∃ c B : ℝ, 0 < c ∧ 0 < B ∧ ∀ w : ℝ, 12 ≤ w →
      ∃ K : ℝ, ∀ {b : ℝ}, K ≤ b → ∀ D : Sides m b, Anchors v D w c B := by
  obtain ⟨M,hM,ht⟩ := tube_bound m
  have hvol := ballVol_pos m
  refine ⟨v/(20*3^m*ballVol m), 2*16^m/ballVol m, by positivity, by positivity, ?_⟩
  intro w hw
  have hw' : 0 < w := by linarith
  refine ⟨max w (4*M*w/v),?_⟩
  intro b hb D S hs hf hbig
  obtain ⟨hwb,hb'⟩ := max_le_iff.mp hb
  have hb0 := D.pos
  obtain ⟨P,hP,hr,hnet⟩ := ready_net hs hw'
  refine ⟨P,hP,?_,fun S' hs' _ => bad_count hw hs hbig hP hr hs'⟩
  let n := ⌊b/(w/4)⌋₊ + 1
  have hnf : (n:ℝ) = (⌊b/(w/4)⌋₊ : ℝ) + 1 := by simp [n]
  have hn : b < n*(w/4) := (div_lt_iff₀ (by positivity)).mp
    (by rw [hnf]; apply Nat.lt_floor_add_one)
  have hnu : (n:ℝ) ≤ 5*b/w := by
    rw [hnf, le_div_iff₀ hw']
    have h := (le_div_iff₀ (show 0 < w/4 by positivity)).mp
      (Nat.floor_le (show 0 ≤ b/(w/4) by positivity))
    linarith
  have herr : vol (tube S w) ≤ v*D.size/4 := by
    apply (ht D S hs hf w hw' hwb).trans
    rw [Sides.size_eq]
    linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ hv).mp hb') D.H_pos.le]
  have h := net_cover hs hf hw' hnet hn
  have hmass : v*D.size/4 ≤ 5*b/w * (P.card * ((3*w)^m * ballVol m)) := by
    apply le_trans _ (mul_le_mul_of_nonneg_right hnu (by positivity :
      0 ≤ (P.card:ℝ) * ((3*w)^m * ballVol m)))
    linarith
  rw [mul_pow] at hmass
  rw [Sides.H]
  field_simp at hmass ⊢
  linarith

end Packing.Boxes
