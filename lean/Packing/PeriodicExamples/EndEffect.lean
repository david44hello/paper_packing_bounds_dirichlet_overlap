-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Packing.Core
public import Packing.PeriodicExamples.Rectangular
public import Packing.PeriodicExamples.Limits

@[expose] public noncomputable section
open MeasureTheory Bornology Filter Set Topology
open scoped Pointwise
namespace Packing.Periodic

namespace EndEffect
open Boxes

/-- Three unit squares with unit vertical period. Only the first two meet, and the third
straddles an end face of the unit-height container. -/
def unit : Sides 1 1 where
  side _ := 1
  pos := one_pos
  sorted := monotone_const
  least := ⟨⟨0,rfl⟩,by rintro _ ⟨i,rfl⟩; exact le_rfl⟩

abbrev e := edges unit
abbrev B := cube 1 3
abbrev U := cube (1+1) 1

def left (i : Fin 3) : ℝ := ![0,1/2,3/2] i
def bottom (i : Fin 3) : ℝ := if i = 2 then 1/2 else 0
def offset (i : Fin 3) : X (1+1) := WithLp.toLp 2 ![left i,bottom i]
def squares (i : Fin 3) := shift U (offset i)

lemma mem_square {i : Fin 3} {x : X (1+1)} :
    x ∈ squares i ↔ x 0 ∈ Ioo (left i) (left i+1) ∧ x 1 ∈ Ioo (bottom i) (bottom i+1) := by
  change (∀ j, x j - offset i j ∈ Ioo 0 1) ↔ _
  rw [Fin.forall_fin_two]
  change (x 0 - left i ∈ Ioo 0 1 ∧ x 1 - bottom i ∈ Ioo 0 1) ↔ _
  simp only [mem_Ioo]
  constructor <;> intro h <;> constructor <;> constructor <;> linarith

lemma sides (i : Fin 3) : 0 ≤ left i ∧ left i ≤ 3/2 ∧ 0 ≤ bottom i ∧ bottom i ≤ 1/2 := by
  fin_cases i <;> norm_num [left,bottom]

lemma motif : Motif U B squares 2 := by
  refine ⟨cube_open _ _,cube_bounded _ _,cube_nonempty _ one_pos,?_,by norm_num,?_⟩
  · intro i
    refine ⟨?_,IsometryEquiv.addRight (offset i),shift_image U _⟩
    intro x hx j
    fin_cases j
    change x 0 ∈ Ioo 0 3
    have hh := (mem_square.mp hx).1
    exact ⟨by linarith [hh.1,sides i],by linarith [hh.2,sides i]⟩
  · intro i x hx j
    fin_cases j
    change -2 ≤ x 1 ∧ x 1 ≤ 2
    have hh := (mem_square.mp hx).2
    constructor <;> linarith [hh.1,hh.2,sides i]

lemma lift_fst (z : lattice e) : lift 1 e z 0 = 0 :=
  congrArg (fun p : X 1 × X 1 => p.1 0) (split_lift 1 e z)

lemma lift_snd (z : lattice e) : lift 1 e z 1 = (z : X 1) 0 :=
  congrArg (fun p : X 1 × X 1 => p.2 0) (split_lift 1 e z)

lemma small {z : lattice e} (hl : -1 < (z : X 1) 0) (hu : (z : X 1) 0 < 1) : z = 0 := by
  by_contra hn
  obtain ⟨i,hi⟩ := edge_separation hn
  fin_cases i
  exact (abs_lt.mpr ⟨hl,hu⟩).not_ge hi

abbrev selected := contained B squares e 1 2

lemma selected_iff (i : Fin 3) (z : lattice e) :
    (i,z) ∈ selected ↔ i ≠ 2 ∧ z = 0 := by
  rw [motif.mem_contained]
  constructor
  · intro h
    let x : X (1+1) := WithLp.toLp 2 ![left i+1/2,bottom i+1/2]
    have hx : x ∈ squares i := by
      apply mem_square.mpr
      change left i+1/2 ∈ Ioo (left i) (left i+1) ∧ bottom i+1/2 ∈ Ioo (bottom i) (bottom i+1)
      constructor <;> constructor <;> linarith
    have hy : x + lift 1 e z ∈ copyAt squares e (i,z) := by
      apply mem_copyAt.mpr
      simpa using hx
    have ht := (mem_box.mp (h hy)).2 0
    change bottom i+1/2 + lift 1 e z 1 ∈ Ioo 0 1 at ht
    rw [lift_snd] at ht
    have hz : z = 0 := small (by linarith [ht.1,sides i]) (by linarith [ht.2,sides i])
    refine ⟨?_,hz⟩
    intro hi
    rw [hi,hz] at ht
    norm_num [bottom] at ht
  · rintro ⟨hi,rfl⟩ x hx
    have hy : x ∈ squares i := by simpa [copyAt,shift] using hx
    refine mem_box.mpr ⟨(motif.reps i).1 hy,fun j => ?_⟩
    fin_cases j
    change x 1 ∈ Ioo 0 1
    simpa [bottom,hi] using (mem_square.mp hy).2

lemma selection : selected = {(0,0),(1,0)} := by
  ext ⟨i,z⟩
  rw [selected_iff]
  fin_cases i <;> simp

lemma meets {i j : Fin 3} {z : lattice e} {x : X (1+1)} (hx : x ∈ squares i)
    (hy : x - lift 1 e z ∈ squares j) (hd : j ≠ i ∨ lift 1 e z ≠ 0) :
    i ≠ 2 ∧ j ≠ 2 ∧ z = 0 := by
  obtain ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩ := mem_square.mp hx
  obtain ⟨⟨h₅,h₆⟩,⟨h₇,h₈⟩⟩ := mem_square.mp hy
  simp only [PiLp.sub_apply,lift_fst,lift_snd,sub_zero] at h₅ h₆ h₇ h₈
  have low (k : Fin 3) (hk : k ≠ 2) : left k ≤ 1/2 := by
    fin_cases k <;> norm_num [left] at *
  have he : i = 2 ↔ j = 2 := by
    constructor
    · intro hi
      by_contra hj
      rw [hi] at h₁
      have hl : left 2 = 3/2 := rfl
      linarith [low j hj]
    · intro hj
      by_contra hi
      rw [hj] at h₅
      have hl : left 2 = 3/2 := rfl
      linarith [low i hi]
  have hb : bottom i = bottom j := by simp [bottom,he]
  have hz : z = 0 := small (by linarith) (by linarith)
  have hi : i ≠ 2 := by
    intro hi
    exact hd.elim (fun hn => hn ((he.mp hi).trans hi.symm)) (fun hn => hn (by rw [hz,map_zero]))
  exact ⟨hi,mt he.mpr hi,hz⟩


lemma affected_eq (i : Fin 3) :
    affected squares (periods 1 e) i =
      if i = 2 then ∅ else squares 0 ∩ squares 1 := by
  ext x
  constructor
  · rintro ⟨hx,j,_,⟨z,rfl⟩,hne,hy⟩
    obtain ⟨hi,hj,hz⟩ := meets hx hy hne
    subst z
    rw [ite_eq_right hi]
    have hji := hne.resolve_right (not_not.mpr (map_zero _))
    have hy' : x ∈ squares j := by simpa [shift] using hy
    rcases (show i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0 by omega) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨hx,hy'⟩
    · exact ⟨hy',hx⟩
  · fin_cases i
    · change x ∈ squares 0 ∩ squares 1 → _
      exact fun h => ⟨h.1,1,0,zero_mem _,Or.inl (by decide),by simpa [shift] using h.2⟩
    · change x ∈ squares 0 ∩ squares 1 → _
      exact fun h => ⟨h.2,0,0,zero_mem _,Or.inl (by decide),by simpa [shift] using h.1⟩
    · exact False.elim

lemma common_volume : vol (squares 0 ∩ squares 1) = 1/2 := by
  let a : Fin (1+1) → ℝ := ![1/2,0]
  let u : Fin (1+1) → ℝ := fun _ => 1
  let K := univ.pi fun i => Ioo (a i) (u i)
  have hle : a ≤ u := by intro i; fin_cases i <;> norm_num [a,u]
  have he : squares 0 ∩ squares 1 = WithLp.ofLp ⁻¹' K := by
    ext x
    simp only [mem_inter_iff,mem_square,mem_preimage,K,Set.mem_pi,mem_univ,forall_const]
    rw [Fin.forall_fin_two]
    norm_num [a,u,left,bottom,mem_Ioo]
    constructor
    · intro h
      constructor <;> constructor <;> linarith
    · intro h
      constructor <;> constructor <;> constructor <;> linarith
  have hm : MeasurableSet K := MeasurableSet.univ_pi fun _ => measurableSet_Ioo
  rw [he,vol,(PiLp.volume_preserving_ofLp (Fin (1+1))).measure_preimage hm.nullMeasurableSet]
  have hh := Real.volume_pi_Ioo_toReal hle
  change (volume K).toReal = _
  apply hh.trans
  change (∏ i : Fin 2, (u i - a i)) = 1/2
  rw [Fin.prod_univ_two]
  norm_num [a,u]

lemma weight_eq (i : Fin 3) : weight squares e i = if i = 2 then 0 else 1/2 := by
  rw [weight, affected_eq]
  split
  · simp [vol]
  · exact common_volume

lemma same_affected (k : Fin selected.card) :
    affected (family squares selected) ⊥ k =
      affected squares (periods 1 e) (label selected k).1 := by
  have hh := (selected_iff (label selected k).1 (label selected k).2).mp (label_mem selected k)
  apply Subset.antisymm
  · simpa only [hh.2,map_zero,shift,sub_zero,ofPred_mem_eq] using
      affected_subset_shift squares selected k
  · rintro x ⟨hx,j,_,⟨z,rfl⟩,hne,hy⟩
    obtain ⟨_,hj,hz⟩ := meets hx hy hne
    subst z
    obtain ⟨l,hl⟩ := label_surj ((selected_iff j 0).mpr ⟨hj,rfl⟩)
    refine ⟨?_,l,0,zero_mem _,Or.inl ?_,?_⟩
    · simpa [family,copyAt,shift,hh.2] using hx
    · intro he
      subst l
      exact hne.elim (fun hn => hn (congrArg Prod.fst hl).symm) (fun hn => hn (map_zero _))
    · simpa [shift,family,copyAt,hl] using hy

lemma square_volume : vol U = 1 := by simp [U,cube_vol _ one_pos]

lemma unit_density : density U B 3 e = 1 := by
  rw [density,square_volume,edges_covol,cube_vol _ (by norm_num : (0:ℝ) < 3)]
  norm_num [Sides.size,unit]

theorem periodic_fraction : overlap squares (periods 1 e) = 1/3 := by
  have ht := motif.reps.total motif.op
  change (∑ i, weight squares e i) / totVol squares = _
  rw [ht, square_volume]
  norm_num [weight_eq,Fin.sum_univ_three]

theorem finite_fraction : overlap (family squares selected) ⊥ = 1/2 := by
  have hsum (i : Fin selected.card) :
      vol (affected (family squares selected) ⊥ i) = 1/2 := by
    rw [same_affected]
    change weight squares e _ = _
    have hne : (label selected i).1 ≠ 2 := ((selected_iff _ _).mp (label_mem selected i)).1
    rw [weight_eq,ite_eq_right hne]
  have ht := (motif.copies_of_subset (b := e) (R := 1) (Finset.Subset.refl _)).total motif.op
  have hs : selected.card = 2 := by rw [selection]; simp
  change totVol (family squares selected) = (selected.card : ℝ) * vol U at ht
  rw [overlap,ht,square_volume]
  simp only [hsum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  norm_num [hs]

/-- At unit height the all-contained selection loses the isolated square only.
Thus its overlap exceeds the limiting fraction despite unit periodic density. -/
theorem overshoot :
    density U B 3 e = 1 ∧
    overlap squares (periods 1 e) < overlap (family squares selected) ⊥ ∧
    Tendsto (fun R : ℝ => overlap (family squares (contained B squares e R 2)) ⊥)
      atTop (𝓝 (1/3)) := by
  refine ⟨unit_density,by rw [periodic_fraction,finite_fraction]; norm_num,?_⟩
  rw [← periodic_fraction]
  exact motif.overlap_limit e (by decide)

end EndEffect

end Packing.Periodic
