-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Packing.Core
public import Packing.PeriodicExamples.Counting
public import Packing.Isometries

@[expose] public noncomputable section
open MeasureTheory Bornology Filter Set Topology
open scoped Pointwise
namespace Packing.Periodic

variable {n r m : ℕ} {U : Set (X (n+r))} {B : Set (X n)}
  {P : Fin m → Set (X (n+r))} {b : Basis r} {c R : ℝ}

abbrev split (n r : ℕ) : X (n+r) ≃L[ℝ] X n × X r := EuclideanSpace.finAddEquivProd

def cylinder (B : Set (X n)) (r : ℕ) : Set (X (n+r)) := (fun x => (split n r x).1) ⁻¹' B

/-- Realize the periods in the free coordinates, leaving the base unchanged. -/
def lift (n : ℕ) (b : Basis r) : lattice b →+ X (n+r) where
  toFun z := (split n r).symm (0,(z : X r))
  map_zero' := by simp
  map_add' z w := by
    rw [← map_add]
    simp

@[simp] lemma split_lift (n : ℕ) (b : Basis r) (z : lattice b) :
    split n r (lift n b z) = (0,(z : X r)) := (split n r).apply_symm_apply _

lemma lift_injective (n : ℕ) (b : Basis r) : Function.Injective (lift n b) := by
  intro z w he
  have h := congrArg (split n r) he
  rw [split_lift, split_lift] at h
  exact Subtype.ext (congrArg Prod.snd h)

abbrev periods (n : ℕ) (b : Basis r) := (lift n b).range

/-- The uniform bound controls all representatives in one period, in fixed coordinates. -/
structure Motif (U : Set (X (n+r))) (B : Set (X n)) (P : Fin m → Set (X (n+r)))
    (c : ℝ) : Prop where
  op : IsOpen U
  bd : IsBounded U
  ne : U.Nonempty
  reps : copies U (cylinder B r) P
  pos : 0 < c
  bound : ∀ i, ∀ x ∈ P i, ∀ j, -c ≤ (split n r x).2 j ∧ (split n r x).2 j ≤ c

lemma reps_bounded (hb : IsBounded U) (h : copies U (cylinder B r) P) (i : Fin m) :
    IsBounded (P i) := by
  obtain ⟨f,hf⟩ := (h i).2
  rw [hf]
  exact f.isometry.lipschitzWith.isBounded_image hb

lemma exists_motif (ho : IsOpen U) (hb : IsBounded U) (hn : U.Nonempty)
    (h : copies U (cylinder B r) P) : ∃ c, Motif U B P c := by
  have hbd : IsBounded (⋃ i, P i) := isBounded_iUnion.mpr (reps_bounded hb h)
  obtain ⟨c,hc,h'⟩ := coord_bound hbd
  exact ⟨c,ho,hb,hn,h,hc,fun i x hx j => h' x (mem_iUnion.mpr ⟨i,hx⟩) (Fin.natAdd n j)⟩

abbrev Label (m : ℕ) (b : Basis r) := Fin m × lattice b

def copyAt (P : Fin m → Set (X (n+r))) (b : Basis r) (p : Label m b) :=
  shift (P p.1) (lift n b p.2)

lemma mem_copyAt {p : Label m b} {x : X (n+r)} :
    x ∈ copyAt P b p ↔ x - lift n b p.2 ∈ P p.1 := Iff.rfl

lemma mem_box {x : X (n+r)} : x ∈ productBox B r R ↔
    (split n r x).1 ∈ B ∧ ∀ j, (split n r x).2 j ∈ Ioo 0 R := Iff.rfl

/-- Keeping a margin of one representative radius suffices for containment. -/
lemma Motif.inside (h : Motif U B P c) {p : Label m b} (hp : p.2 ∈ points b R c) :
    copyAt P b p ⊆ productBox B r R := by
  intro x hx
  have hy := mem_copyAt.mp hx
  have hbase : (split n r (x - lift n b p.2)).1 ∈ B := (h.reps p.1).1 hy
  have hbd := h.bound _ _ hy
  simp only [map_sub,split_lift,Prod.fst_sub,Prod.snd_sub,sub_zero,PiLp.sub_apply] at hbase hbd
  refine mem_box.mpr ⟨hbase,fun j => ?_⟩
  have hz := (mem_points b R c p.2).mp hp j
  exact ⟨by linarith [hz.1, (hbd j).1], by linarith [hz.2, (hbd j).2]⟩

lemma Motif.outside (h : Motif U B P c) {p : Label m b}
    (hp : copyAt P b p ⊆ productBox B r R) : p.2 ∈ points b R (-c) := by
  obtain ⟨f,hf⟩ := (h.reps p.1).2
  obtain ⟨x,hx⟩ : (P p.1).Nonempty := hf.symm ▸ h.ne.image f
  have hz := (mem_box.mp (hp (a := x + lift n b p.2)
    (mem_copyAt.mpr (by simpa using hx)))).2
  simp only [map_add,split_lift,Prod.snd_add,PiLp.add_apply] at hz
  refine (mem_points _ _ _ _).mpr fun j => ?_
  exact ⟨by linarith [(hz j).1,(h.bound _ _ hx j).2],
    by linarith [(hz j).2,(h.bound _ _ hx j).1]⟩

/-- A rectangular selection of complete periods, with a common margin for all representatives. -/
def block (m : ℕ) (b : Basis r) (R a : ℝ) : Finset (Label m b) :=
  Finset.univ ×ˢ points b R a

@[simp] lemma mem_block (p : Label m b) (R a : ℝ) :
    p ∈ block m b R a ↔ p.2 ∈ points b R a := by simp [block]

open Classical

/-- Test containment separately for each labelled copy. -/
def contained (B : Set (X n)) (P : Fin m → Set (X (n+r))) (b : Basis r) (R c : ℝ) :=
  (block m b R (-c)).filter (fun p => copyAt P b p ⊆ productBox B r R)

lemma Motif.mem_contained (h : Motif U B P c) (b : Basis r) (R : ℝ) (p : Label m b) :
    p ∈ contained B P b R c ↔ copyAt P b p ⊆ productBox B r R := by
  rw [contained, Finset.mem_filter, mem_block]
  exact ⟨And.right, fun hp => ⟨h.outside hp,hp⟩⟩

lemma Motif.block_subset (h : Motif U B P c) (b : Basis r) (R : ℝ) :
    block m b R c ⊆ contained B P b R c := by
  intro p hp
  exact (h.mem_contained b R p).mpr (h.inside ((mem_block _ _ _).mp hp))

def label (s : Finset (Label m b)) (i : Fin s.card) : Label m b :=
  (s.equivFin.symm i).val

lemma label_mem (s : Finset (Label m b)) (i : Fin s.card) : label s i ∈ s :=
  (s.equivFin.symm i).property

lemma label_inj (s : Finset (Label m b)) : Function.Injective (label s) :=
  fun _ _ h => s.equivFin.symm.injective (Subtype.ext h)

lemma label_surj {s : Finset (Label m b)} {p : Label m b} (hp : p ∈ s) :
    ∃ i, label s i = p := by
  refine ⟨s.equivFin ⟨p,hp⟩, ?_⟩
  simp [label]

/-- The finite configuration uses a separate index for each representative and period. -/
def family (P : Fin m → Set (X (n+r))) (s : Finset (Label m b)) (i : Fin s.card) :=
  copyAt P b (label s i)

lemma Motif.copies_of_subset (h : Motif U B P c) {s : Finset (Label m b)}
    (hs : s ⊆ contained B P b R c) : copies U (productBox B r R) (family P s) := by
  intro i
  refine ⟨(h.mem_contained b R _).mp (hs (label_mem s i)),?_⟩
  obtain ⟨f,hf⟩ := (h.reps (label s i).1).2
  refine ⟨f.trans (IsometryEquiv.addRight (lift n b (label s i).2)),?_⟩
  rw [family,copyAt,shift_image,hf, image_image]
  rfl

end Packing.Periodic
