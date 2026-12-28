-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Packing.PackingBounds
public import Packing.Absorb

@[expose] public noncomputable section
open MeasureTheory Bornology Filter Set Topology
open scoped Function
namespace Packing

open scoped Pointwise
namespace Retained

variable {d m : ℕ} {U S : Set (X d)} {P F : Fin m → Set (X d)} {α ρ k ζ q : ℝ}

def fraction (m : ℕ) (U S : Set (X d)) : ℝ := m * vol U / vol S

structure Family (U S : Set (X d)) (P F : Fin m → Set (X d)) (α : ℝ) : Prop where
  op : IsOpen U
  bd : IsBounded U
  ne : U.Nonempty
  outer : IsOpen S
  bounded : IsBounded S
  positive : 0 < vol S
  copies : Packing.copies U S P
  overlap : Packing.overlap P ⊥ ≤ α
  nz : 0 < totVol P
  upper : fraction m U S ≤ 3
  opened : ∀ i, IsOpen (F i)
  sub : ∀ i, F i ⊆ P i
  pair : Pairwise (Disjoint on F)

namespace Family
variable (h : Family U S P F α)
include h

theorem original (i : Fin m) : IsBounded (P i) := h.bounded.subset (h.copies i).1
theorem inner (i : Fin m) : IsBounded (F i) := (h.original i).subset (h.sub i)
theorem un : (⋃ i, F i) ⊆ S := iUnion_subset fun i => (h.sub i).trans (h.copies i).1
theorem scaled (hq : 0 < q) : Stability.Enclosed (dilate q (⋃ i, F i)) (dilate q S) :=
  ⟨(isOpen_iUnion h.opened).smul₀ hq.ne', h.outer.smul₀ hq.ne', h.bounded.smul₀ q,
    image_mono h.un, by rw [Boxes.vol_scale S hq]; exact mul_pos (pow_pos hq d) h.positive⟩

theorem excess : fraction m U S - 1 ≤ 3 * α := by
  have hα := (overlap_nonneg P ⊥).trans h.overlap
  have h1 := overlap_volume_le (fun i => ⟨h.copies.opens h.op i,h.original i⟩)
    ⟨h.outer,h.bounded⟩ (fun i => (h.copies i).1)
  have h2 := (div_le_iff₀ h.nz).mp h.overlap
  have h3 := (div_le_iff₀ h.positive).mp h.upper
  rw [h.copies.total h.op] at h1 h2
  rw [sub_le_iff_le_add, fraction, div_le_iff₀ h.positive]
  linarith only [h1,h2,mul_le_mul_of_nonneg_left h3 hα]

theorem torsion_le (hd : 2 ≤ d) (hq : 0 < q) :
    torsion (dilate q (⋃ i, F i)) ≤ q^(d+2) * ((m : ℝ) * torsion U) := by
  rw [torsion_dilate (by omega) (isOpen_iUnion h.opened) (h.bounded.subset h.un) hq]
  apply mul_le_mul_of_nonneg_left _ (pow_pos hq _).le
  refine (torsion_union_le (by omega) h.opened h.inner h.pair).trans ?_
  calc
    _ ≤ ∑ _i : Fin m, torsion U := by
      apply Finset.sum_le_sum
      intro i _
      refine (torsion_mono (by omega) (h.opened i) (h.copies.opens h.op i)
        (h.original i) (h.sub i)).trans_eq ?_
      obtain ⟨f,hf⟩ := (h.copies i).2
      rw [hf, Motion.torsion d f U h.op h.bd]
    _ = _ := by simp

theorem chord_le (hq : 0 < q) (e : X d) (he : ‖e‖ = 1) :
    ∃ u : Fin m → X d, pieces (dilate q (⋃ i, F i)) (fun i => dilate q (F i)) u ∧
      chords (fun i => dilate q (F i)) u ≤ q^(d+1)*((m : ℝ)*chord U e) := by
  choose f hf using fun i => (h.copies i).2
  let u := fun i => (f i).toRealLinearIsometryEquiv e
  have hu (i) : ‖u i‖ = 1 := ((f i).toRealLinearIsometryEquiv.norm_map e).trans he
  refine ⟨u,⟨fun i => ⟨(h.opened i).smul₀ hq.ne',(h.inner i).smul₀ q,hu i⟩,?_,image_iUnion⟩,?_⟩
  · intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,heq⟩
    have hyx : y = x := by simpa [smul_smul,hq.ne'] using congrArg (fun p : X d => q⁻¹ • p) heq
    exact Set.disjoint_left.mp (h.pair hij) hx (hyx ▸ hy)
  · calc
      _ ≤ ∑ _i : Fin m, q^(d+1)*chord U e := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [chord_dilate (hu i) hq]
        apply mul_le_mul_of_nonneg_left _ (pow_pos hq _).le
        refine (chord_mono (h.opened i) (h.copies.opens h.op i) (h.original i) (h.sub i)
          (hu i)).trans_eq ?_
        rw [hf i,motion_chord _ h.op]
      _ = _ := by simp; ring

theorem count_le (hd : 2 ≤ d) (hq : 0 < q) :
    (∑ i, N (F i) (q^2)) ≤ N (dilate q (⋃ i, F i)) 1 := by
  rw [count_dilate (by omega) (isOpen_iUnion h.opened) (h.bounded.subset h.un) hq,mul_one]
  exact sum_N_disjoint (by omega) h.opened h.inner h.pair (q^2)

theorem sum_eq (E : ℝ) : (∑ i, N (P i) E) = (m : ℝ)*N U E := by
  have hh (i) : N (P i) E = N U E := by
    obtain ⟨f,hf⟩ := (h.copies i).2
    rw [hf, Motion.count d f U h.op h.bd]
  rw [Finset.sum_congr rfl (fun i _ => hh i)]
  simp

end Family
end Retained
end Packing
