-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Packing.Localized
public import Packing.PhaseCosts
public import Packing.PhaseCosts.RealTransfer
public import Packing.RepeatedTrials

@[expose] public section
namespace Packing
open PhaseCosts.Realify
namespace Stability
variable {d : ℕ}

/-- Lemmas 3.2 and 3.3, for the same pair of cutoffs and with a fixed
positive gain coefficient in each estimate. The transfer on real paths is the
finite-dimensional estimate in the companion paper on high frequencies. -/
theorem torus_comparisons (hd : 2 ≤ d) (ht : RealTransfer) :
    ∃ κ : Cutoffs, 4 * variation κ ≤ 1/4 ∧
      Soft d κ (traceFloor d / (4 * Real.pi)) ∧
      ∃ δ : ℝ, 0 < δ ∧ Signed d κ (traceFloor d / (4 * Real.pi) / 4) δ := by
  obtain ⟨κ,hκ⟩ := SmoothCutoff.choose 4 (by norm_num)
  have hp := Packing.PhaseCosts.phaseCosts_four (Packing.PhaseCosts.hermitian_transfer ht) hd κ
  exact ⟨κ,hκ,lemma_3_2 hd hp hκ,signed_from_phase hd hp hκ⟩

/-- Theorem 3.1, including the cube estimate and the two directions of the
criterion for asymptotic equality. -/
theorem stability (hd : 2 ≤ d) (ht : RealTransfer) (hh : H81) : Bound d :=
  localized hd hh (A := 4) (by norm_num)
    (Packing.PhaseCosts.phaseCosts_four (Packing.PhaseCosts.hermitian_transfer ht) hd)
    (RepeatedTrials.for_localized hd)

end Stability
end Packing
