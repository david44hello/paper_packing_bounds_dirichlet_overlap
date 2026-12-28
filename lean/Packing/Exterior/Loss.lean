-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Subadditivity of the Dirichlet loss and restriction to a disjoint open component.
module
public import Packing.Core
public import Packing.Exterior.Merge
public import Packing.Restrictions

@[expose] public noncomputable section
open MeasureTheory Set Metric Filter Topology
open scoped ContDiff ENNReal
namespace Packing.Exterior
open Stability
open Packing.Geometry
variable {d : ℕ} {P R : Set (X d)} {u v : X d → ℝ}

theorem merge_cost (ho : IsOpen P) (hb : Bornology.IsBounded P)
    (hr : IsOpen R) (hbr : Bornology.IsBounded R)
    (hu : u ∈ HeatDomain.testFunctions P) (hv : v ∈ HeatDomain.testFunctions R) :
    loss (P ∪ R) ≤ HeatDomain.cost P 1 u + HeatDomain.cost R 1 v := by
  apply le_of_forall_pos_le_add
  intro ε hp
  have hn : 0 ≤ vol (P ∪ R) := ENNReal.toReal_nonneg
  let δ := ε / (vol (P ∪ R) + 1)
  have hδ : 0 < δ := by unfold δ; positivity
  have he : vol (P ∪ R) * δ ≤ ε := by
    refine (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hδ.le).trans_eq ?_
    exact mul_div_cancel₀ _ (by positivity)
  have hm := merge_test hδ hu hv
  refine (loss_cost hm).trans ?_
  rw [cost_eq (ho.union hr) (hb.union hbr) hm, cost_eq ho hb hu, cost_eq hr hbr hv]
  have hi := density_integrable ho hb hu
  have hj := density_integrable hr hbr hv
  have hk : Integrable ((P ∪ R).indicator (fun _ => δ)) :=
    (integrableOn_const (hb.union hbr).measure_lt_top.ne).integrable_indicator (ho.union hr).measurableSet
  have hij : Integrable (fun x => density P u x + density R v x) := hi.add hj
  have hh := integral_mono (density_integrable (ho.union hr) (hb.union hbr) hm)
    (show Integrable (fun x => density P u x + density R v x + (P ∪ R).indicator (fun _ => δ) x)
      from hij.add hk) (merge_density hδ hu hv)
  rw [integral_add hij hk, integral_add hi hj, integral_indicator (ho.union hr).measurableSet,
    setIntegral_const,smul_eq_mul] at hh
  exact hh.trans (add_le_add_right he _)

/-- Finite subadditivity needs no regularity at the interface of the two open sets. -/
theorem loss_union (ho : IsOpen P) (hb : Bornology.IsBounded P)
    (hr : IsOpen R) (hbr : Bornology.IsBounded R) :
    loss (P ∪ R) ≤ loss P + loss R := by
  rw [← sub_le_iff_le_add]
  refine le_csInf ⟨_,0,(HeatDomain.testFunctions P).zero_mem,rfl⟩ ?_
  rintro _ ⟨u,hu,rfl⟩
  rw [sub_le_iff_le_add, ← sub_le_iff_le_add']
  refine le_csInf ⟨_,0,(HeatDomain.testFunctions R).zero_mem,rfl⟩ ?_
  rintro _ ⟨v,hv,rfl⟩
  exact sub_le_iff_le_add'.mpr (merge_cost ho hb hr hbr hu hv)

theorem loss_unions {n : ℕ} {D : Fin n → Set (X d)} (ho : ∀ i, IsOpen (D i))
    (hb : ∀ i, Bornology.IsBounded (D i)) :
    loss (⋃ i, D i) ≤ ∑ i, loss (D i) := by
  suffices ∀ s : Finset (Fin n), loss (⋃ i ∈ s, D i) ≤ ∑ i ∈ s, loss (D i) by
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa [vol] using (loss_le_volume (∅ : Set (X d)))
  | @insert i s hi ih =>
    have hbo : Bornology.IsBounded (⋃ i ∈ s, D i) :=
      (Bornology.isBounded_iUnion.mpr hb).subset (iUnion₂_subset fun j _ => subset_iUnion D j)
    rw [Finset.set_biUnion_insert, Finset.sum_insert hi]
    exact (loss_union (ho i) (hb i) (isOpen_biUnion fun j _ => ho j) hbo).trans
      (add_le_add_right ih _)

theorem loss_component (ho : IsOpen P) (hr : IsOpen R) (hb : Bornology.IsBounded (P ∪ R))
    (hs : Disjoint P R) : loss P ≤ loss (P ∪ R) := by
  refine le_csInf ⟨_,0,(HeatDomain.testFunctions (P ∪ R)).zero_mem,rfl⟩ ?_
  rintro _ ⟨u,hu,rfl⟩
  let D : Bool → Set (X d) := fun i => if i then R else P
  have hd (i) : IsOpen (D i) := by cases i <;> simp [D,ho,hr]
  have hdj : Pairwise (fun i j => Disjoint (D i) (D j)) := by
    intro i j hij
    cases i <;> cases j
    · exact (hij rfl).elim
    · exact hs
    · exact hs.symm
    · exact (hij rfl).elim
  have hu' : u ∈ HeatDomain.testFunctions (⋃ i, D i) := by
    rw [show (⋃ i, D i) = P ∪ R by
      refine subset_antisymm (iUnion_subset ?_) (union_subset (subset_iUnion D false) (subset_iUnion D true))
      intro i
      cases i
      · exact subset_union_left
      · exact subset_union_right]
    exact hu
  have hv : P.indicator u ∈ HeatDomain.testFunctions P := indicator_mem_testFunctions hd hdj hu' false
  have he : fderiv ℝ (P.indicator u) = P.indicator (fderiv ℝ u) := fderiv_indicator_test hd hdj hu' false
  have hp := hb.subset (show P ⊆ P ∪ R from subset_union_left)
  refine (loss_cost hv).trans ?_
  rw [cost_eq ho hp hv, cost_eq (ho.union hr) hb hu]
  apply integral_mono (density_integrable ho hp hv) (density_integrable (ho.union hr) hb hu)
  intro x
  by_cases hx : x ∈ P
  · simp [density,err,grad,he,hx]
  · have hz : grad (P.indicator u) x = 0 := by simp [grad,he,hx]
    simpa [density,err,hx,hz] using density_nonneg (P ∪ R) u x

end Packing.Exterior
