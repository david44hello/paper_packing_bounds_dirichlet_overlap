-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Iterate sine and cosine splits while charging the total gradient cost just once.
module
public import Packing.Core
public import Packing.Exterior.IMS

@[expose] public noncomputable section
open MeasureTheory Set Metric Filter Topology
open scoped ContDiff ENNReal
namespace Packing.Exterior
open Stability
variable {d n : ℕ} {F : Set (X d)} {U : X d → ℝ} {M B : ℝ}
  {θ : Fin n → X d → ℝ} {D R : Fin n → Set (X d)}

def penalty (θ : Fin n → X d → ℝ) (s : Finset (Fin n)) (x : X d) :=
  ∑ i ∈ s, gradSq (θ i) x

def rest (F : Set (X d)) (R : Fin n → Set (X d)) (s : Finset (Fin n)) :=
  F ∩ ⋂ i ∈ s, R i

theorem penalty_nonneg (θ : Fin n → X d → ℝ) (s : Finset (Fin n)) (x : X d) :
    0 ≤ penalty θ s x := Finset.sum_nonneg fun _ _ => grad_nonneg _ _

theorem penalty_cont (hθ : ∀ i, ContDiff ℝ ∞ (θ i)) (s : Finset (Fin n)) :
    Continuous (penalty θ s) := continuous_finsetSum _ fun i _ => grad_cont (hθ i)

theorem penalty_mono (θ : Fin n → X d → ℝ) (s : Finset (Fin n)) (x : X d) :
    penalty θ s x ≤ penalty θ Finset.univ x :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) fun _ _ _ => grad_nonneg _ _

theorem penalty_pot (F : Set (X d)) (hθ : ∀ i, ContDiff ℝ ∞ (θ i))
    (hp : ∀ x, penalty θ Finset.univ x ≤ B) (s : Finset (Fin n)) :
    Potential F (penalty θ s) B :=
  ⟨(penalty_cont hθ s).aestronglyMeasurable, Eventually.of_forall fun x =>
    ⟨penalty_nonneg θ s x, (penalty_mono θ s x).trans (hp x)⟩⟩

/-- Retain the sine branch at each stage and recursively split the cosine branch.
The full penalty dominates the sum of angle energies incurred at every earlier stage.
This yields a smooth square partition without differentiating a pointwise maximum. -/
theorem ims_family (hd : 1 ≤ d) (ho : IsOpen F) (hb : Bornology.IsBounded F)
    (hD : ∀ i, IsOpen (D i)) (hsub : ∀ i, D i ⊆ F) (hR : ∀ i, IsOpen (R i))
    (hθ : ∀ i, ContDiff ℝ ∞ (θ i))
    (hl : ∀ i, F ∩ tsupport (waveS (θ i)) ⊆ D i)
    (hr : ∀ i, tsupport (waveC (θ i)) ⊆ R i)
    (hU : Potential F U M) (hB : 0 ≤ M + B)
    (hp : ∀ x, penalty θ Finset.univ x ≤ B) :
    potentialCount F 1 U ≤
      (∑ i, potentialCount (D i) 1 (U + penalty θ Finset.univ)) +
        heatConstant d (M + B) * vol (rest F R Finset.univ) := by
  have op (s : Finset (Fin n)) : IsOpen (rest F R s) :=
    ho.inter (isOpen_biInter_finset fun i _ => hR i)
  have opt (s) : Potential F (U + penalty θ s) (M + B) :=
    add_pot hU (penalty_pot F hθ hp s)
  have bound (s : Finset (Fin n)) :
      potentialCount F 1 U ≤ (∑ i ∈ s, potentialCount (D i) 1 (U + penalty θ Finset.univ)) +
        potentialCount (rest F R s) 1 (U + penalty θ s) := by
    induction s using Finset.induction_on with
    | empty =>
      have he : penalty θ ∅ = 0 := by ext; simp [penalty]
      simp [he, rest]
    | @insert i s hi ih =>
      have he : rest F R (insert i s) = rest F R s ∩ R i := by
        ext x
        simp only [rest, mem_inter_iff, mem_iInter, Finset.mem_insert]
        grind
      have eq (x) : (U + penalty θ s) x + gradSq (θ i) x =
          (U + penalty θ (insert i s)) x := by
        simp [penalty, Finset.sum_insert hi, add_comm, add_left_comm]
      have h := ims_step hd (op s) (hD i) (op (insert i s)) (hb.subset (hsub i))
        (hb.subset (show rest F R (insert i s) ⊆ F from inter_subset_left)) (hθ i)
        (fun _ hx => hl i ⟨hx.1.1, hx.2⟩)
        (by rw [he]; exact inter_subset_inter_right _ (hr i))
        (sub_pot (opt s) inter_subset_left) hB
        (sub_pot (opt Finset.univ) (hsub i)) (sub_pot (opt (insert i s)) inter_subset_left)
        (Eventually.of_forall fun x => (eq x).le.trans (add_le_add_right (penalty_mono θ _ x) _))
        (Eventually.of_forall fun x => (eq x).le)
      rw [Finset.sum_insert hi]
      linarith only [h, ih]
  exact (bound Finset.univ).trans (add_le_add_right
    (free_heat_bound hd (op Finset.univ) (hb.subset inter_subset_left) hB
      (sub_pot (opt Finset.univ) inter_subset_left)) _)

end Packing.Exterior
