-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Compare recovered masses by loss subadditivity and disjointness of the original cores.
module
public import Packing.Core
public import HeatDomain.Gain
public import Packing.Exterior.Loss
public import Packing.Exterior.Recovered
public import Packing.Exterior.Cubes

@[expose] public noncomputable section
open MeasureTheory Set Metric Filter Topology
open scoped ContDiff ENNReal
namespace Packing.Exterior
open Stability
variable {d : ℕ}

/-- The only excess in summing the volumes of the retained pieces is in the collars. -/
theorem excess_volume {n : ℕ} {C Q D : Fin n → Set (X d)}
    (hc : ∀ i, IsOpen (C i)) (hp : Pairwise (fun i j => Disjoint (C i) (C j)))
    (hb : ∀ i, Bornology.IsBounded (Q i)) (ho : ∀ i, IsOpen (D i))
    (hs : ∀ i, D i ⊆ Q i) :
    (∑ i, vol (D i)) ≤ vol (⋃ i, D i) + ∑ i, vol (Q i \ C i) := by
  have hd (i) := (hb i).subset (hs i)
  have he (i) : vol (D i) ≤ vol (D i ∩ C i) + vol (Q i \ C i) := by
    refine vol_union_le ((hd i).subset inter_subset_left) ((hb i).subset sdiff_subset) ?_
    intro x hx
    by_cases hm : x ∈ C i
    · exact Or.inl ⟨hx,hm⟩
    · exact Or.inr ⟨hs i hx,hm⟩
  refine (Finset.sum_le_sum (fun i _ => he i)).trans ?_
  rw [Finset.sum_add_distrib]
  have hv : vol (⋃ i, D i ∩ C i) = ∑ i, vol (D i ∩ C i) :=
    measureReal_iUnion_fintype (μ := volume) (f := fun i => D i ∩ C i)
      (fun _ _ hij => (hp hij).mono inter_subset_right inter_subset_right)
      (fun i => ((ho i).inter (hc i)).measurableSet)
      (fun i => ((hd i).subset inter_subset_left).measure_lt_top.ne)
  rw [← hv]
  exact add_le_add_left (measureReal_mono (iUnion_mono fun i => inter_subset_left)
    (Bornology.isBounded_iUnion.mpr hd).measure_lt_top.ne) _

/-- This variational argument avoids assuming trace regularity of the original open set. -/
theorem recovery (d : ℕ) : Recovery d := by
  intro n F C Q D G hf hb hc hp _ _ hq hd hg hs ht hj
  have hDQ (i) : D i ⊆ Q i := subset_union_left.trans (ht i)
  have hdb (i) := (hq i).subset (hDQ i)
  have hl := loss_unions hd hdb
  have hm : vol (⋃ i, D i) - loss (⋃ i, D i) ≤ vol F - loss F :=
    HeatDomain.recovered_mono (isOpen_iUnion hd) hf hb.measure_lt_top.ne (iUnion_subset hs) one_pos
  have hv := excess_volume hc hp hq hd hDQ
  have hi (i) : vol (D i ∪ G i) - loss (D i ∪ G i) ≤ vol (D i) + vol (G i) - loss (D i) :=
    sub_le_sub (measureReal_union_le _ _) (loss_component (hd i) (hg i) ((hq i).subset (ht i)) (hj i))
  refine (Finset.sum_le_sum fun i _ => hi i).trans ?_
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  linarith only [hl,hm,hv]

end Packing.Exterior
