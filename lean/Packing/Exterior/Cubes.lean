-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Sum volumes and arbitrary nonnegative potentials against the multiplicity bound.
module
public import Packing.Core
public import Packing.Exterior.Charges

@[expose] public noncomputable section
open MeasureTheory Set Metric Filter Topology
open scoped ContDiff ENNReal
namespace Packing.Exterior
open Stability
open Filler
variable {d n : ℕ} {S F : Set (X d)} {K b : ℝ} {C Q D : Fin n → Set (X d)}

theorem Cubes.cover (h : Cubes S K b C Q) (ho : IsOpen S) (hb : Bornology.IsBounded S) :
    vol S - K * b * loss S ≤ (∑ i, vol (S ∩ Q i)) ∧
    (∑ i, vol (S ∩ Q i)) ≤ vol S + K * b * loss S := by
  have hu : IsOpen (⋃ i, C i) := isOpen_iUnion h.core
  have hv : vol (S \ ⋃ i, C i) + vol (S ∩ ⋃ i, C i) = vol S :=
    measureReal_sdiff_add_inter hu.measurableSet hb.measure_lt_top.ne
  have he : vol (S ∩ ⋃ i, C i) = ∑ i, vol (S ∩ C i) := by
    rw [inter_iUnion]
    exact measureReal_iUnion_fintype (μ := volume) (f := fun i => S ∩ C i)
      (fun _ _ hij => (h.disjoint hij).mono inter_subset_right inter_subset_right)
      (fun i => (ho.inter (h.core i)).measurableSet)
      (fun _ => (hb.subset inter_subset_left).measure_lt_top.ne)
  rw [he] at hv
  constructor
  · refine le_trans ?_ (Finset.sum_le_sum fun i _ => show vol (S ∩ C i) ≤ vol (S ∩ Q i) from
      measureReal_mono (inter_subset_inter_right _ (h.subset i)) (hb.subset inter_subset_left).measure_lt_top.ne)
    linarith only [hv, h.omitted]
  · have hq (i) : vol (S ∩ Q i) ≤ vol (S ∩ C i) + vol (Q i \ C i) :=
      vol_union_le (hb.subset inter_subset_left) ((h.bounded i).subset sdiff_subset)
        (fun x hx => by
          by_cases hc : x ∈ C i
          · exact Or.inl ⟨hx.1,hc⟩
          · exact Or.inr ⟨hx.2,hc⟩)
    refine (Finset.sum_le_sum (fun i _ => hq i)).trans ?_
    rw [Finset.sum_add_distrib]
    exact add_le_add (by linarith only [hv, show 0 ≤ vol (S \ ⋃ i, C i) from ENNReal.toReal_nonneg])
      h.collars

theorem Cubes.mult (h : Cubes S K b C Q) (hp : 0 < b) (hs : ∀ i, D i ⊆ Q i) :
    Multiplicity D K := by
  intro x
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) (h.enlarged x)
  by_cases hx : x ∈ D i
  · rw [indicator_of_mem hx, indicator_of_mem (self_subset_thickening (by positivity) _ (hs i hx))]
  · rw [indicator_of_notMem hx]
    exact indicator_nonneg (fun _ _ => zero_le_one) _

theorem Cubes.weights (h : Cubes S K b C Q) (hp : 0 < b)
    (hd : ∀ i, IsOpen (D i)) (hs : ∀ i, D i ⊆ Q i) (hdf : ∀ i, D i ⊆ F)
    {f : X d → ℝ} (hi : IntegrableOn f F) (hn : ∀ᵐ x ∂volume.restrict F, 0 ≤ f x) :
    (∑ i, ∫ x in D i, f x) ≤ K * ∫ x in F, f x := by
  have he (i) : (∫ x in D i, f x) = ∫ x in F, (D i).indicator f x := by
    rw [integral_indicator (hd i).measurableSet, Measure.restrict_restrict (hd i).measurableSet,
      inter_eq_self_of_subset_left (hdf i)]
  have hI (i) : IntegrableOn ((D i).indicator f) F := hi.indicator (hd i).measurableSet
  simp_rw [he]
  rw [← integral_finsetSum _ (fun i _ => hI i), ← integral_const_mul]
  apply integral_mono_ae (integrable_finsetSum _ fun i _ => hI i) (hi.const_mul _)
  filter_upwards [hn] with x hx
  have hz := mul_le_mul_of_nonneg_right (h.mult hp hs x) hx
  rw [Finset.sum_mul] at hz
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) hz
  by_cases hm : x ∈ D i <;> simp [hm]

def collar (C Q : Fin n → Set (X d)) (b : ℝ) :=
  ⋃ i, thickening (b/4) (Q i \ C i)

theorem Cubes.collar_vol (h : Cubes S K b C Q) :
    volume (collar C Q b) ≠ ⊤ ∧ vol (collar C Q b) ≤ K * b * loss S := by
  have hb : Bornology.IsBounded (collar C Q b) :=
    Bornology.isBounded_iUnion.mpr fun i => ((h.bounded i).subset sdiff_subset).thickening
  exact ⟨hb.measure_lt_top.ne, (measureReal_iUnion_fintype_le _).trans h.thick⟩

end Packing.Exterior
