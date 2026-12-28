-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Packing.Core
public import Packing.PhaseCosts.Approximation

/-!
# Torus phase costs, the packing paper, version 1 §§3.1 and 3.3

The sole input to the uniform estimate is the finite-dimensional comparison
`HermitianTransfer`, deduced from the real estimate in RealTransfer.lean. The Fourier reduction, step approximation, matrix estimates, lattice
counts and projection argument are proved here for every admissible cutoff.
-/

@[expose] public noncomputable section
namespace Packing.PhaseCosts
open Stability

/-- A common value works for all cutoffs and all d ≥ 2. -/
theorem phaseCosts_four (ht : HermitianTransfer) {d : ℕ} (hd : 2 ≤ d) (κ : Cutoffs) :
    Stability.PhaseCosts d κ 4 := by
  cases d with
  | zero => omega
  | succ d => exact phase_of_cut κ (cut_of_steps ht (stepApproximation d κ))

theorem phaseCosts (ht : HermitianTransfer) {d : ℕ} (hd : 2 ≤ d) :
    ∃ A : ℝ, 0 < A ∧ ∀ κ : Cutoffs, Stability.PhaseCosts d κ A :=
  ⟨4,by norm_num,phaseCosts_four ht hd⟩

theorem uniform (ht : HermitianTransfer) :
    ∀ d : ℕ, 2 ≤ d → ∃ A : ℝ, 0 < A ∧ ∀ κ : Cutoffs, Stability.PhaseCosts d κ A :=
  fun _ hd => phaseCosts ht hd

end Packing.PhaseCosts
