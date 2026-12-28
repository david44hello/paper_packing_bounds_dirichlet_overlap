-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Control the potential in the retained pieces and extend it by zero across the filler.
module
public import Packing.Core
public import Packing.Exterior.Estimate

@[expose] public noncomputable section
open MeasureTheory Set Metric Filter Topology
open scoped ContDiff ENNReal
namespace Packing.Exterior
open Stability
variable {d n : ℕ} {S F G : Set (X d)} {K b M : ℝ} {C Q : Fin n → Set (X d)}
  {U : X d → ℝ}

theorem Cubes.potential (h : Cubes S K b C Q) (he : Enclosed F S)
    (hp : 0 < b) (hu : Potential F U M) :
    Potential F (U + A S C b) (M + topCost d K / b^2) :=
  add_pot hu (penalty_pot F (h.angle_diff he.outer he.bounded hp)
    (h.bound he.outer he.bounded hp) Finset.univ)

theorem Cubes.cost (h : Cubes S K b C Q) (he : Enclosed F S)
    (hp : 1 ≤ b) (hk : 1 ≤ K) (hu : Potential F U M) :
    (∑ i, ∫ x in kept F (Q i) (smooth S b), (U + A S C b) x) ≤
      K * ((∫ x in F, U x) + sumCost d K * loss S / b) := by
  have bp : 0 < b := by linarith
  have hg := (smooth_diff he.outer he.bounded bp).continuous
  have hv := h.potential he bp hu
  have hi := h.integral he.outer he.bounded hp hk
  refine (h.weights bp (fun i => open_kept he.inner (h.op i) hg)
    (fun i x hx => hx.1.2) (fun i x hx => hx.1.1) (int_pot he.inner_bounded hv)
    (hv.2.mono fun _ hx => hx.1)).trans ?_
  rw [integral_add' (int_pot he.inner_bounded hu) hi.1.integrableOn]
  refine mul_le_mul_of_nonneg_left (add_le_add_right ?_ _) (zero_le_one.trans hk)
  exact (setIntegral_le_integral hi.1 (Eventually.of_forall fun x => penalty_nonneg _ _ x)).trans hi.2

theorem indicator_potential (ho : IsOpen F) (hm : 0 ≤ M) (hu : Potential F U M) :
    Potential (F ∪ G) (F.indicator U) M := by
  have hi : AEStronglyMeasurable (F.indicator U) volume :=
    (aestronglyMeasurable_indicator_iff ho.measurableSet).mpr hu.1
  refine ⟨hi.restrict,ae_restrict_of_ae ?_⟩
  filter_upwards [(ae_restrict_iff' ho.measurableSet).mp hu.2] with x hx
  by_cases h : x ∈ F
  · rw [indicator_of_mem h]
    exact hx h
  rw [indicator_of_notMem h]
  exact ⟨le_rfl,hm⟩

theorem indicator_count (ho : IsOpen F) (U : X d → ℝ) :
    potentialCount F 1 (F.indicator U) = potentialCount F 1 U := by
  have he (u : X d → ℝ) : (∫ x in F, F.indicator U x * u x^2) = ∫ x in F, U x * u x^2 :=
    setIntegral_congr_fun ho.measurableSet fun _ hx => by rw [indicator_of_mem hx]
  simp only [potentialCount,potentialEigenvalue,Stability.upperBounds,he]

theorem indicator_cost (ho : IsOpen F) (U : X d → ℝ) (G : Set (X d)) :
    (∫ x in F ∪ G, F.indicator U x) = ∫ x in F, U x := by
  rw [integral_indicator ho.measurableSet, Measure.restrict_restrict ho.measurableSet,
    inter_eq_self_of_subset_left subset_union_left]

end Packing.Exterior
