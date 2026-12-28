-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Packing.EndResults
public import Packing.ChordBound
public import Packing.StabilityBridge
public import Packing.GramFactor
public import Packing.PeriodicField
public import Packing.Filler
public import Packing.Product

@[expose] public noncomputable section
open MeasureTheory Bornology Filter Set Topology
open scoped Function
namespace Packing

namespace Stability

/-- The Gram factors and continuous shell estimates are proved internally. -/
theorem from_phase_and_trials {d : ℕ} (hd : 2 ≤ d) (hh : H81)
    {κ : Cutoffs} {A B : ℝ} (hA : 0 < A) (hslow : A * variation κ ≤ 1/4)
    (phase : PhaseCosts d κ A) (rep : Repetition d κ B) (loc : Localization d) : Bound d :=
  stability_of_trials hd hh hA hslow phase (GramFactor.factors d κ) rep loc

theorem signed_from_phase {d : ℕ} (hd : 2 ≤ d) {κ : Cutoffs} {A : ℝ}
    (hp : PhaseCosts d κ A) (hk : A * variation κ ≤ 1/4) :
    ∃ δ : ℝ, 0 < δ ∧ Signed d κ (traceFloor d / (4 * Real.pi) / 4) δ :=
  lemma_3_3 hd hp hk (GramFactor.factors d κ)

end Stability

namespace Filler

theorem from_periodic_trials {d : ℕ} (hd : 2 ≤ d) (hh : Stability.H81)
    {A : ℝ} (loc : Section3IMS d Stability.potentialCount A)
    (rep : Repetition d Stability.potentialCount (coverCost d A))
    (ch : ChordField d) : Bound d :=
  with_shared_inputs hd hh loc rep (PeriodicField.torsionField hd) ch

end Filler
end Packing
