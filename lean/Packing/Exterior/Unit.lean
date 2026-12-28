-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Assemble the enclosed-domain filling with an attractive potential at unit width.
module
public import Packing.Core
public import Packing.Exterior.Weight
public import Packing.Exterior.Comparison
public import Packing.Stability.Filling

@[expose] public noncomputable section
open MeasureTheory Set Metric Filter Topology
open scoped ContDiff ENNReal
namespace Packing.Exterior
open Stability
variable {d n : ℕ} {S F : Set (X d)} {K J M B : ℝ} {C Q : Fin n → Set (X d)}
  {U : X d → ℝ}

theorem Cubes.unit (h : Cubes S K 1 C Q) (hd : 1 ≤ d)
    (he : Enclosed F S) (hk : 1 ≤ K) (hm : 0 < M) (hu : Potential F U M)
    (hj : K ≤ J) (hf : fillCost d K ≤ J) (hb : K ≤ B)
    (hs : K * sumCost d K ≤ B) (hc : countCost d K M ≤ B) :
    Nonempty (Filling F S U J B (M + topCost d K) n) := by
  let g := smooth S 1
  let D := fun i => kept F (Q i) g
  let G := fun i => filler (Q i) g
  let V := U + A S C 1
  let W := fun i => (D i).indicator V
  have hg : Continuous g := (smooth_diff he.outer he.bounded one_pos).continuous
  have hD (i) : IsOpen (D i) := open_kept he.inner (h.op i) hg
  have hG (i) : IsOpen (G i) := open_filler (h.op i) hg
  have hdF (i) : D i ⊆ F := fun _ hx => hx.1.1
  have hsub (i) : D i ∪ G i ⊆ Q i := union_subset (fun _ hx => hx.1.2) inter_subset_left
  have hsep (i) : Disjoint (D i) (G i) := sep _ _ _
  have hv : Potential F V (M + topCost d K) := by
    simpa only [one_pow, div_one] using h.potential he one_pos hu
  have hn := loss_ge_zero S
  have hcost := mul_le_mul_of_nonneg_right hj hn
  have hcov := h.cover he.outer he.bounded
  simp only [mul_one] at hcov
  refine ⟨⟨Q, G, D, W, fun i => ⟨(hD i).union (hG i), h.op i, h.bounded i,
    hsub i, h.positive i⟩, h.cube, hG, fun i => ⟨hD i,hdF i⟩, hsep, ?_, ?_,
    h.total.trans (mul_le_mul_of_nonneg_right hj he.positive.le),
    (sub_le_sub_left hcost _).trans hcov.1, hcov.2.trans (add_le_add_right hcost _),
    ?_, ?_, ?_, ?_⟩⟩
  · exact fun i => indicator_potential (hD i) (add_nonneg hm.le (top_nn d hk)) (sub_pot hv (hdF i))
  · exact fun i _ hx => indicator_of_notMem (disjoint_right.mp (hsep i) hx) _
  · have hfill := h.fill he.outer he.bounded le_rfl hk
    rw [mul_one] at hfill
    exact hfill.trans (mul_le_mul_of_nonneg_right hf hn)
  · have hcol := h.collars
    rw [mul_one] at hcol
    exact (recovery d he.inner he.inner_bounded h.core h.disjoint h.subset h.op h.bounded hD hG hdF
      hsub hsep).trans (add_le_add_right (hcol.trans hcost) _)
  · have hW (i) : (∫ x in D i ∪ G i, W i x) = ∫ x in D i, V x :=
      indicator_cost (hD i) V (G i)
    simp_rw [hW]
    refine (h.cost he le_rfl hk hu).trans ?_
    rw [div_one, mul_add, ← mul_assoc, mul_add B, add_comm (B * loss S)]
    exact add_le_add (mul_le_mul_of_nonneg_right hb hu.nonneg) (mul_le_mul_of_nonneg_right hs hn)
  · have hW (i) : potentialCount (D i) 1 (W i) = potentialCount (D i) 1 V :=
      indicator_count (hD i) V
    simp_rw [hW]
    have hc' := h.keep hd he le_rfl hk hm.le hu
    rw [mul_one] at hc'
    exact hc'.trans (add_le_add_right (mul_le_mul_of_nonneg_right hc hn) _)

theorem localization_of_covering (hd : 1 ≤ d) (h : Covering d) :
    Stability.Localization d := by
  obtain ⟨K,hk,hc⟩ := h
  let J := max K (fillCost d K)
  refine ⟨J,hk.trans (le_max_left _ _),?_⟩
  intro M hm
  let B := max K (max (K * sumCost d K) (countCost d K M))
  have hb : K ≤ B := le_max_left _ _
  have hp : 0 < K := lt_of_lt_of_le zero_lt_one hk
  refine ⟨B, M + topCost d K, hp.trans_le hb, add_pos_of_pos_of_nonneg hm (top_nn d hk),?_⟩
  intro F S he U hu
  obtain ⟨n,C,Q,hQ⟩ := hc he.outer he.bounded he.positive 1 le_rfl
  exact ⟨n,hQ.unit hd he hk hm hu (le_max_left _ _) (le_max_right _ _) hb
    ((le_max_left _ _).trans (le_max_right _ _)) ((le_max_right _ _).trans (le_max_right _ _))⟩

end Packing.Exterior
