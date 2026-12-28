-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Packing.Core

@[expose] public noncomputable section
namespace Packing

open MeasureTheory Set
open scoped Function

variable {d m : ℕ}

theorem affected_subset (P : Fin m → Set (X d))
    (Λ : AddSubgroup (X d)) (i : Fin m) :
    affected P Λ i ⊆ P i := by
  intro x hx
  exact hx.1

theorem isOpen_affected {P : Fin m → Set (X d)}
    (hP : ∀ i, IsOpen (P i)) (Λ : AddSubgroup (X d)) (i : Fin m) :
    IsOpen (affected P Λ i) := by
  refine isOpen_iff_mem_nhds.mpr ?_
  intro x hx
  rcases hx with ⟨hxi, j, h, hΛ, hne, hxj⟩
  have hj : IsOpen (shift (P j) h) :=
    (hP j).preimage
      (show Continuous (fun y : X d => y - h) from
        continuous_id.sub continuous_const)
  refine mem_nhds_iff.mpr
    ⟨P i ∩ shift (P j) h, ?_, (hP i).inter hj, hxi, hxj⟩
  intro y hy
  exact ⟨hy.1, j, h, hΛ, hne, hy.2⟩

/-- The part of a piece covered by no other indexed translate. -/
def uniquePart (P : Fin m → Set (X d)) (Λ : AddSubgroup (X d))
    (i : Fin m) : Set (X d) :=
  P i \ affected P Λ i

theorem uniquePart_subset (P : Fin m → Set (X d))
    (Λ : AddSubgroup (X d)) (i : Fin m) :
    uniquePart P Λ i ⊆ P i := by
  intro x hx
  exact hx.1

theorem measurableSet_uniquePart {P : Fin m → Set (X d)}
    (hP : ∀ i, IsOpen (P i)) (Λ : AddSubgroup (X d)) (i : Fin m) :
    MeasurableSet (uniquePart P Λ i) := by
  exact (hP i).measurableSet.inter
    (isOpen_affected hP Λ i).measurableSet.compl

theorem pairwise_disjoint_uniquePart (P : Fin m → Set (X d))
    (Λ : AddSubgroup (X d)) :
    Pairwise (Disjoint on uniquePart P Λ) := by
  intro i j hij
  refine Set.disjoint_left.mpr ?_
  intro x hxi hxj
  have hxj' : x ∈ P j := hxj.1
  apply hxi.2
  refine ⟨hxi.1, j, 0, Λ.zero_mem, Or.inl (Ne.symm hij), ?_⟩
  change x - 0 ∈ P j
  rw [sub_zero]
  exact hxj'

theorem vol_uniquePart {P : Fin m → Set (X d)}
    (hP : ∀ i, IsOpen (P i))
    (hb : ∀ i, Bornology.IsBounded (P i))
    (Λ : AddSubgroup (X d)) (i : Fin m) :
    vol (uniquePart P Λ i) = vol (P i) - vol (affected P Λ i) := by
  exact measureReal_sdiff (μ := volume)
    (affected_subset P Λ i)
    (isOpen_affected hP Λ i).measurableSet
    (hb i).measure_lt_top.ne

/-- Subtracting the affected volumes leaves precisely the volume
of the disjoint union of the unique parts. -/
theorem totVol_sub_sum_vol_affected_eq_vol_iUnion_uniquePart
    {P : Fin m → Set (X d)}
    (hP : ∀ i, IsOpen (P i))
    (hb : ∀ i, Bornology.IsBounded (P i))
    (Λ : AddSubgroup (X d)) :
    totVol P - (∑ i, vol (affected P Λ i)) =
      vol (⋃ i, uniquePart P Λ i) := by
  have hf (i : Fin m) : volume (uniquePart P Λ i) ≠ ⊤ :=
    ((hb i).subset (uniquePart_subset P Λ i)).measure_lt_top.ne
  unfold totVol
  rw [← Finset.sum_sub_distrib]
  calc
    _ = ∑ i, vol (uniquePart P Λ i) := by
      refine Finset.sum_congr rfl ?_
      intro i _
      exact (vol_uniquePart hP hb Λ i).symm
    _ = vol (⋃ i, uniquePart P Λ i) := by
      exact (measureReal_iUnion_fintype (μ := volume)
        (f := uniquePart P Λ)
        (pairwise_disjoint_uniquePart P Λ)
        (measurableSet_uniquePart hP Λ) hf).symm

theorem totVol_sub_sum_vol_affected_le_vol
    {P : Fin m → Set (X d)} {S : Set (X d)}
    (hP : ∀ i, IsOpen (P i))
    (hS : Bornology.IsBounded S)
    (hsub : ∀ i, P i ⊆ S)
    (Λ : AddSubgroup (X d)) :
    totVol P - (∑ i, vol (affected P Λ i)) ≤ vol S := by
  have hb (i : Fin m) : Bornology.IsBounded (P i) :=
    hS.subset (hsub i)
  have hu : (⋃ i, uniquePart P Λ i) ⊆ S := by
    refine Set.iUnion_subset ?_
    intro i
    exact (uniquePart_subset P Λ i).trans (hsub i)
  rw [totVol_sub_sum_vol_affected_eq_vol_iUnion_uniquePart hP hb Λ]
  exact measureReal_mono (μ := volume) hu hS.measure_lt_top.ne

/-- The overlap volume inequality for a finite family of bounded
open sets contained in a bounded open set. -/
theorem overlap_volume_le
    {P : Fin m → Set (X d)} {S : Set (X d)}
    (hP : ∀ i, IsOpen (P i) ∧ Bornology.IsBounded (P i))
    (hS : IsOpen S ∧ Bornology.IsBounded S)
    (hsub : ∀ i, P i ⊆ S) :
    totVol P - (∑ i, vol (affected P ⊥ i)) ≤ vol S := by
  exact totVol_sub_sum_vol_affected_le_vol
    (fun i => (hP i).1) hS.2 hsub ⊥

theorem sum_vol_affected_le_totVol {P : Fin m → Set (X d)}
    (hb : ∀ i, Bornology.IsBounded (P i))
    (Λ : AddSubgroup (X d)) :
    (∑ i, vol (affected P Λ i)) ≤ totVol P := by
  unfold totVol
  refine Finset.sum_le_sum ?_
  intro i _
  exact measureReal_mono (μ := volume)
    (affected_subset P Λ i) (hb i).measure_lt_top.ne

theorem overlap_nonneg (P : Fin m → Set (X d))
    (Λ : AddSubgroup (X d)) :
    0 ≤ overlap P Λ := by
  unfold overlap totVol
  exact div_nonneg
    (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)
    (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)

theorem overlap_le_one {P : Fin m → Set (X d)}
    (hb : ∀ i, Bornology.IsBounded (P i))
    (Λ : AddSubgroup (X d)) :
    overlap P Λ ≤ 1 := by
  have ht : 0 ≤ totVol P := by
    unfold totVol
    exact Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  unfold overlap
  rcases ht.eq_or_lt with hzero | hpos
  · simp [← hzero]
  · apply (div_le_iff₀ hpos).mpr
    rw [one_mul]
    exact sum_vol_affected_le_totVol hb Λ

/-- The normalized overlap lies in the closed unit interval,
including when the total volume vanishes. -/
theorem overlap_bounds {P : Fin m → Set (X d)}
    (hb : ∀ i, Bornology.IsBounded (P i))
    (Λ : AddSubgroup (X d)) :
    0 ≤ overlap P Λ ∧ overlap P Λ ≤ 1 :=
  ⟨overlap_nonneg P Λ, overlap_le_one hb Λ⟩

end Packing
