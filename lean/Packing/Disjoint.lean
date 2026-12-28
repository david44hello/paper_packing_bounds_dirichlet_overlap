-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Packing.Container
public import Packing.Stability.DirectSum

@[expose] public noncomputable section
open MeasureTheory Bornology Filter Set Topology
open scoped Function
namespace Packing

theorem sum_N_disjoint {d : ℕ} (hd : 1 ≤ d) : CountSum d := by
  intro m P ho hb hp E
  have bound (s : Finset (Fin m)) :
      (∑ i ∈ s, N (P i) E) ≤ N (⋃ i ∈ s, P i) E := by
    induction s using Finset.induction_on with
    | empty => simp [N,HeatDomain.count]
    | @insert a s ha ih =>
      have hdis : Disjoint (P a) (⋃ i ∈ s, P i) := by
        simp only [Set.disjoint_iUnion_right]
        intro i hi
        exact hp (by rintro rfl; exact ha hi)
      have hos := isOpen_iUnion fun i => isOpen_iUnion fun _ : i ∈ s => ho i
      have hbs : IsBounded (P a ∪ ⋃ i ∈ s, P i) :=
        (hb a).union ((isBounded_iUnion.mpr hb).subset (iUnion₂_subset_iUnion _ _))
      have hh := Stability.direct_sum_le hd (ho a) hos hbs hdis (le_refl 0)
        (Stability.Potential.zero _ (le_refl 0)) (fun _ _ => rfl) E
      rw [Finset.sum_insert ha, Finset.set_biUnion_insert]
      simp only [Stability.potentialCount_zero] at hh
      exact (add_le_add le_rfl ih).trans hh
  simpa using bound Finset.univ

end Packing
