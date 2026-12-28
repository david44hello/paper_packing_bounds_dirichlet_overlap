-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Parallel short chords of a large convex set occupy uniformly little volume.
module
public import Packing.Core
public import Packing.Boxes.Exit

@[expose] public noncomputable section
open MeasureTheory Set Bornology Filter
open scoped Pointwise ENNReal Topology
namespace Packing.Boxes
variable {m : ℕ} {U : Set (X (m+1))} {v b k : ℝ}

variable {S : Set (X m)} {D : Sides m b} {z x c : X m} {r : ℝ}

def thin (S : Set (X m)) (z : X m) := exits S z ∩ exits S (-z)

lemma thin_meas (hs : Usable S) (z : X m) : MeasurableSet (thin S z) :=
  (exits_meas hs.1.measurableSet _).inter (exits_meas hs.1.measurableSet _)

lemma thin_bd (hs : Usable S) (z : X m) : IsBounded (thin S z) :=
  (exits_bd hs.2.1 z).subset inter_subset_left

/-- Extend a short-chord layer a distance b along its own lines.
Its disjoint translates are contained in the tripled box. -/
lemma sweep (hs : Usable S) (D : Sides m b) (hr : 0 < r) (hz : ‖z‖ ≤ r) :
    ∃ E : Set (X m), IsBounded E ∧ MeasurableSet E ∧
      (∀ y ∈ E, ∃ x ∈ S, ‖y-x‖ ≤ b) ∧
      b/r * vol (thin S z) ≤ vol E ∧
      ∀ y ∈ E, ∃ x ∈ thin S z, ∃ t : ℝ, y = x + t • z := by
  let n := ⌊b/r⌋₊ + 1
  let f := fun i : ℕ => shift (thin S z) ((i:ℝ) • z)
  have hd : (Finset.range n : Set ℕ).PairwiseDisjoint f := by
    have hij {i j : ℕ} (h : i < j) : Disjoint (f i) (f j) :=
      (translates_disjoint (z := z) hs.2.2 h).mono (fun _ hx => hx.1) (fun _ hx => hx.1)
    intro i _ j _ hij'
    exact hij'.lt_or_gt.elim (fun h => hij h) (fun h => (hij h).symm)
  have hm (i) : MeasurableSet (f i) := shift_meas (thin_meas hs z) _
  have hb (i) : IsBounded (f i) := shift_bd (thin_bd hs z) _
  refine ⟨⋃ i ∈ Finset.range n, f i, ?_, ?_, ?_, ?_, ?_⟩
  · exact (isBounded_biUnion_finset _).mpr (fun i _ => hb i)
  · exact (Finset.range n).measurableSet_biUnion fun i _ => hm i
  · intro y hy
    obtain ⟨i,hi,hy⟩ := mem_iUnion₂.mp hy
    refine ⟨y - (i:ℝ) • z, hy.1.1, ?_⟩
    rw [sub_sub_cancel, norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _)]
    have hi' : (i:ℝ) ≤ b/r := (Nat.cast_le.mpr
      (Nat.le_of_lt_succ (Finset.mem_range.mp hi))).trans
        (Nat.floor_le (div_nonneg D.pos.le hr.le))
    exact (mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg i)).trans ((le_div_iff₀ hr).mp hi')
  · apply le_trans _ (pack_le _ _ hd (fun i _ => hm i) (fun i _ => hb i)
      (a := vol (thin S z)) (fun _ _ => (shift_vol _ _).ge))
    rw [Finset.card_range]
    exact mul_le_mul_of_nonneg_right (by simpa [n] using (Nat.lt_floor_add_one (b/r)).le)
      ENNReal.toReal_nonneg
  · intro y hy
    obtain ⟨i,_,hy⟩ := mem_iUnion₂.mp hy
    exact ⟨_,hy,i, (sub_add_cancel y ((i:ℝ) • z)).symm⟩

lemma long_chord (hs : Usable S) (hf : Fits D S) (hr : 0 < r) (hz : ‖z‖ ≤ r)
    (hbig : 2*(3^m*r*D.H) < vol S) :
    ∃ c ∈ S, c+z ∈ S ∧ c+(-z) ∈ S := by
  by_contra! hn
  have hsub : S ⊆ exits S z ∪ exits S (-z) := by
    intro x hx
    by_cases hx' : x+z ∈ S
    · exact Or.inr ⟨hx,hn x hx hx'⟩
    · exact Or.inl ⟨hx,hx'⟩
  have h := (vol_mono hsub ((exits_bd hs.2.1 _).union (exits_bd hs.2.1 _))).trans
    (measureReal_union_le _ _)
  change vol S ≤ vol (exits S z) + vol (exits S (-z)) at h
  linarith [exits_bound hs hf hr hz, exits_bound hs hf hr (z := -z) (by simpa)]

lemma thin_short (hs : Usable S) (hx : x ∈ thin S z) {a t : ℝ}
    (ht : 1 ≤ t) (h₁ : x+(a+t) • z ∈ S) (h₂ : x+(a-t) • z ∈ S) : False := by
  rcases le_total 0 a with h|h
  · exact beyond hs.2.2 hx.1 (show 1 ≤ a+t by linarith) h₁
  · apply beyond hs.2.2 hx.2 (show 1 ≤ t-a by linarith)
    rwa [smul_neg, ← neg_smul, neg_sub]

/-- Shrinking a swept layer about a long chord opens up the corresponding
parallel chords. Distinct shrink factors therefore produce disjoint sweeps. -/
lemma shrink_disjoint (hs : Usable S) {L : ℝ} (hp : c + L • z ∈ S)
    (hn : c + (-(L • z)) ∈ S) {E : Set (X m)}
    (he : ∀ y ∈ E, ∃ x ∈ thin S z, ∃ t : ℝ, y = x + t • z)
    {s t : ℝ} (ht : 0 < t) (hst : t < s) (hL : s ≤ (s-t)*L) :
    Disjoint (shift (dilate s E) ((1-s) • c)) (shift (dilate t E) ((1-t) • c)) := by
  refine disjoint_left.mpr ?_
  rintro y ⟨x,hx,hx'⟩ ⟨u,hu,hu'⟩
  obtain ⟨x,hxt,a,rfl⟩ := he x hx
  obtain ⟨u,hut,b,rfl⟩ := he u hu
  have hsp := ht.trans hst
  have hα : 0 ≤ t/s := by positivity
  have hβ : 0 ≤ (s-t)/s := div_nonneg (by linarith) hsp.le
  have hab : t/s + (s-t)/s = 1 := by field_simp; ring
  have hbase : (t/s) • u + ((s-t)/s) • c = x + ((s*a-t*b)/s) • z := by
    apply (smul_right_injective _ hsp.ne')
    simp only [smul_add,smul_smul,mul_div_cancel₀ _ hsp.ne']
    change s • (x + a • z) = _ at hx'
    change t • (u + b • z) = _ at hu'
    rw [show t • u + (s-t) • c = t • (u + b • z) + (s-t) • c - (t*b) • z by module,
      hu', show y - (1-t) • c + (s-t) • c = y - (1-s) • c by module, ← hx']
    module
  have h₁ := hs.2.2 hut.1.1 hp hα hβ hab
  have h₂ := hs.2.2 hut.1.1 hn hα hβ hab
  rw [smul_add, ← add_assoc, hbase, smul_smul, add_assoc, ← add_smul] at h₁
  rw [smul_add, ← add_assoc, hbase, smul_neg,smul_smul, add_assoc, ← sub_eq_add_neg,
    ← sub_smul] at h₂
  exact thin_short hs hxt ((by rw [div_mul_eq_mul_div]; exact (one_le_div hsp).mpr hL) :
    1 ≤ (s-t)/s*L) h₁ h₂

lemma thin_pack (hs : Usable S) (hf : Fits D S) (hr : 0 < r) (hz : ‖z‖ ≤ r)
    {n : ℕ} (hn : 0 < (n:ℝ)) (hbig : 2*(3^m*(2*n*r)*D.H) < vol S) :
    (n:ℝ)*(1/2)^m * vol (thin S z) ≤ 3^m*r*D.H := by
  obtain ⟨E,hb,hm,he,he',he''⟩ := sweep hs D hr hz
  have hnz : ‖(2*(n:ℝ)) • z‖ ≤ 2*n*r := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity)]
    gcongr
  obtain ⟨c,hc,hp,hneg⟩ := long_chord hs hf (by positivity) hnz hbig
  let s := fun i : ℕ => 1-(i:ℝ)/(2*n)
  have h₁ (i : ℕ) : s i ≤ 1 := sub_le_self _ (by positivity)
  have h₂ (i : ℕ) (hi : i ∈ Finset.range n) : 1/2 ≤ s i := by
    have h : (i:ℝ) < n := by exact_mod_cast Finset.mem_range.mp hi
    unfold s
    rw [le_sub_comm, div_le_iff₀ (by positivity)]
    linarith
  have h₃ (i : ℕ) (hi : i ∈ Finset.range n) : 0 < s i :=
    lt_of_lt_of_le (by norm_num) (h₂ i hi)
  let f := fun i => shift (dilate (s i) E) ((1-s i) • c)
  have hd' {i j : ℕ} (hj : j ∈ Finset.range n) (hij : i < j) : Disjoint (f i) (f j) := by
    have hij' : (i:ℝ)+1 ≤ j := by exact_mod_cast hij
    refine shrink_disjoint hs hp hneg he'' (h₃ j hj) ?_ ?_
    · unfold s
      gcongr
    · apply (h₁ i).trans
      unfold s
      field_simp
      linarith
  have hd : (Finset.range n : Set ℕ).PairwiseDisjoint f := by
    intro i hi j hj hij
    exact hij.lt_or_gt.elim (fun h => hd' hj h) (fun h => (hd' hi h).symm)
  have hfit : Fits (D.scale (show (0:ℝ) < 3 by norm_num)) (⋃ i ∈ Finset.range n, f i) := by
    apply hf.enlarge
    intro y hy
    obtain ⟨i,hi,x,hx,hxy⟩ := mem_iUnion₂.mp hy
    obtain ⟨u,hu,hdist⟩ := he x hx
    refine ⟨s i • u + (1-s i) • c, hs.2.2 hu hc (h₃ i hi).le (sub_nonneg.mpr (h₁ i))
      (by ring), ?_⟩
    change s i • x = _ at hxy
    rw [eq_add_of_sub_eq hxy.symm,add_sub_add_right_eq_sub,← smul_sub,norm_smul,
      Real.norm_of_nonneg (h₃ i hi).le]
    exact (mul_le_of_le_one_left (norm_nonneg _) (h₁ i)).trans hdist
  have htot := (pack_le (Finset.range n) f hd
    (fun i hi => shift_meas ((measurableEmbedding_const_smul₀ (h₃ i hi).ne').measurableSet_image' hm) _)
    (fun i _ => shift_bd (hb.smul₀ _) _)
    (a := (1/2)^m * vol E) (fun i hi => by
      unfold f
      rw [shift_vol, vol_scale E (h₃ i hi)]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (h₂ i hi) m)
        ENNReal.toReal_nonneg)).trans hfit.vol_le
  rw [Finset.card_range, Sides.size_scale] at htot
  have hhh := (mul_le_mul_of_nonneg_left he'
    (show 0 ≤ (n:ℝ)*(1/2)^m by positivity)).trans (show _ ≤ 3^m*D.size by rw [mul_assoc]; exact htot)
  rw [div_mul_eq_mul_div, ← mul_div_assoc, div_le_iff₀ hr] at hhh
  rw [Sides.H, ← mul_div_assoc, le_div_iff₀ D.pos]
  linarith only [hhh]

lemma thin_bound (hv : 0 < v) (hr : 0 < r) {η : ℝ} (he : 0 < η) (m : ℕ) :
    ∃ K : ℝ, ∀ {b : ℝ}, K ≤ b → ∀ (D : Sides m b) S, Usable S → Fits D S →
      v*D.size ≤ vol S → ∀ z : X m, ‖z‖ ≤ r → vol (thin S z) ≤ η*D.H := by
  obtain ⟨n,hn⟩ := exists_nat_gt (3^m*r / ((1/2)^m*η))
  have hn' : 0 < (n:ℝ) := lt_trans (by positivity) hn
  refine ⟨2*3^m*(2*n*r)/v + 1, ?_⟩
  intro b hb D S hs hf hbig z hz
  have h : 2*3^m*(2*n*r) < b*v := (div_lt_iff₀ hv).mp (by linarith)
  have h0 : 2*(3^m*(2*n*r)*D.H) < vol S := by
    apply lt_of_lt_of_le _ hbig
    rw [Sides.size_eq]
    linarith only [mul_lt_mul_of_pos_right h D.H_pos]
  apply le_of_mul_le_mul_left _ (show 0 < (n:ℝ)*(1/2)^m by positivity)
  apply (thin_pack hs hf hr hz hn' h0).trans
  linarith only [mul_lt_mul_of_pos_right ((div_lt_iff₀ (by positivity)).mp hn) D.H_pos]

end Packing.Boxes
