-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Packing.Core
public import Packing.PeriodicExamples.Truncation

@[expose] public noncomputable section
open MeasureTheory Bornology Filter Set Topology
open scoped Pointwise
namespace Packing.Periodic

variable {n r m : ℕ} {U : Set (X (n+r))} {B : Set (X n)}
  {P : Fin m → Set (X (n+r))} {b : Basis r} {c R : ℝ} {s : Finset (Label m b)}

/-- Omitting neighbours only shrinks the affected part of each retained copy. -/
lemma affected_subset_shift (P : Fin m → Set (X (n+r))) (s : Finset (Label m b))
    (i : Fin s.card) : affected (family P s) ⊥ i ⊆
      shift (affected P (periods n b) (label s i).1) (lift n b (label s i).2) := by
  rintro x ⟨hx,j,y,hy,hne,hj⟩
  have he : y = 0 := hy
  subst y
  change x - 0 ∈ family P s j at hj
  rw [sub_zero] at hj
  refine ⟨hx,(label s j).1, lift n b ((label s j).2 - (label s i).2),
    ⟨_,rfl⟩,?_,?_⟩
  · by_contra! h
    have hz := (lift_injective n b) (h.2.trans (map_zero _).symm)
    exact hne.elim (fun hji => hji (label_inj s (Prod.ext h.1 (sub_eq_zero.mp hz)))) (fun hn => hn rfl)
  · change x - lift n b (label s i).2 - lift n b ((label s j).2 - (label s i).2) ∈ P (label s j).1
    rw [map_sub, sub_sub_sub_cancel_right]
    exact hj

/-- A neighbouring translate is wholly contained if the original centre is at least
three representative radii from the faces. -/
lemma Motif.neighbour (h : Motif U B P c) {i j : Fin m} {z w : lattice b}
    (hz : z ∈ points b R (3*c)) {x : X (n+r)} (hx : x ∈ P i)
    (hy : x - lift n b w ∈ P j) : (j,z+w) ∈ contained B P b R c := by
  apply (h.mem_contained _ _ _).mpr
  apply h.inside
  refine (mem_points _ _ _ _).mpr fun k => ?_
  have h₁ := h.bound i x hx k
  have h₂ := h.bound j _ hy k
  simp only [map_sub,split_lift,Prod.snd_sub,PiLp.sub_apply] at h₂
  have h₃ := (mem_points b R _ z).mp hz k
  change c < (z : X r) k + (w : X r) k ∧ (z : X r) k + (w : X r) k < R - c
  constructor <;> linarith [h₃.1,h₃.2]

lemma Motif.affected_eq (h : Motif U B P c) (i : Fin (contained B P b R c).card)
    (hi : (label (contained B P b R c) i).2 ∈ points b R (3*c)) :
    affected (family P (contained B P b R c)) ⊥ i =
      shift (affected P (periods n b) (label (contained B P b R c) i).1)
        (lift n b (label (contained B P b R c) i).2) := by
  refine Subset.antisymm (affected_subset_shift _ _ _) ?_
  let t := contained B P b R c
  let z := (label t i).2
  rintro x ⟨hx,j,_,⟨w,rfl⟩,hne,hj⟩
  obtain ⟨k,hk⟩ := label_surj (h.neighbour hi hx hj)
  refine ⟨hx,k,0,by simp,Or.inl ?_,?_⟩
  · intro he
    subst k
    have hfst := congrArg Prod.fst hk
    have hsnd : z = z + w := congrArg Prod.snd hk
    have hw : w = 0 := add_left_cancel (hsnd.symm.trans (add_zero z).symm)
    exact hne.elim (fun hn => hn hfst.symm) (fun hn => hn (by rw [hw,map_zero]))
  · change x - 0 - lift n b (label t k).2 ∈ P (label t k).1
    change label t k = (j,z+w) at hk
    rw [sub_zero,hk]
    change x - lift n b (z+w) ∈ P j
    rw [map_add, ← sub_sub]
    exact hj

def weight (P : Fin m → Set (X (n+r))) (b : Basis r) (i : Fin m) :=
  vol (affected P (periods n b) i)

lemma weight_nonneg (P : Fin m → Set (X (n+r))) (b : Basis r) (i : Fin m) :
    0 ≤ weight P b i := ENNReal.toReal_nonneg

lemma Motif.vol_affected_le (h : Motif U B P c) (s : Finset (Label m b)) (i : Fin s.card) :
    vol (affected (family P s) ⊥ i) ≤ weight P b (label s i).1 := by
  have hb := (reps_bounded h.bd h.reps (label s i).1).subset
    (affected_subset P (periods n b) _)
  apply le_trans (measureReal_mono (affected_subset_shift P s i) (μ := volume) ?_)
  · exact le_of_eq (shift_vol _ _)
  · rw [shift_image]
    exact ((IsometryEquiv.addRight _).isometry.lipschitzWith.isBounded_image hb).measure_lt_top.ne

lemma sum_label (s : Finset (Label m b)) (g : Label m b → ℝ) :
    ∑ i, g (label s i) = ∑ p ∈ s, g p :=
  (Equiv.sum_comp s.equivFin.symm (fun p => g p.val)).trans (Finset.sum_attach s g)

lemma sum_block (m : ℕ) (b : Basis r) (R a : ℝ) (g : Fin m → ℝ) :
    (∑ p ∈ block m b R a, g p.1) = ((points b R a).card : ℝ) * ∑ i, g i := by
  rw [block, Finset.sum_product]
  simp [Finset.mul_sum]

def numerator (P : Fin m → Set (X (n+r))) (s : Finset (Label m b)) :=
  ∑ i, vol (affected (family P s) ⊥ i)

lemma Motif.numerator_le (h : Motif U B P c) {a : ℝ}
    (hs : s ⊆ block m b R a) :
    numerator P s ≤ ((points b R a).card : ℝ) * ∑ i, weight P b i := by
  calc
    numerator P s ≤ ∑ i, weight P b (label s i).1 :=
      Finset.sum_le_sum fun i _ => h.vol_affected_le s i
    _ = ∑ p ∈ s, weight P b p.1 := sum_label s (fun p => weight P b p.1)
    _ ≤ ∑ p ∈ block m b R a, weight P b p.1 :=
      Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => weight_nonneg _ _ _)
    _ = _ := sum_block _ _ _ _ _

lemma Motif.deep_subset (h : Motif U B P c) (b : Basis r) (R : ℝ) :
    block m b R (3*c) ⊆ contained B P b R c := by
  intro p hp
  apply h.block_subset
  rw [mem_block,mem_points] at hp ⊢
  exact fun j => ⟨by linarith [(hp j).1,h.pos], by linarith [(hp j).2,h.pos]⟩

lemma Motif.le_numerator (h : Motif U B P c) (b : Basis r) (R : ℝ) :
    ((points b R (3*c)).card : ℝ) * ∑ i, weight P b i ≤
      numerator P (contained B P b R c) := by
  classical
  let t := contained B P b R c
  let s := block m b R (3*c)
  let f (p : Label m b) := if p ∈ s then weight P b p.1 else 0
  have hs : t.filter (fun p => p ∈ s) = s := by
    ext p
    exact Finset.mem_filter.trans ⟨And.right, fun hp => ⟨h.deep_subset b R hp,hp⟩⟩
  calc
    _ = ∑ p ∈ s, weight P b p.1 := (sum_block _ _ _ _ _).symm
    _ = ∑ p ∈ t, f p := by simp only [f, ← Finset.sum_filter, hs]
    _ = ∑ i, f (label t i) := (sum_label _ _).symm
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      by_cases hi : label t i ∈ s
      · rw [show f (label t i) = weight P b (label t i).1 from ite_eq_left hi,
          h.affected_eq i ((mem_block _ _ _).mp hi), shift_vol]
        exact le_rfl
      · rw [show f (label t i) = 0 from ite_eq_right hi]
        exact ENNReal.toReal_nonneg

end Packing.Periodic
