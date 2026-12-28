-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Packing.Exterior
public import Packing.Reductions

@[expose] public noncomputable section
namespace Packing
variable {d : ℕ}

theorem Stability.localized (hd : 2 ≤ d) (hh : Stability.H81)
    {A : ℝ} (hA : 0 < A) (phase : ∀ κ, Stability.PhaseCosts d κ A)
    (rep : ∀ κ, ∃ B, Stability.Repetition d κ B) : Stability.Bound d :=
  Stability.from_uniform_phase hd hh hA phase rep (Exterior.localization hd)

theorem localized_filler (hd : 2 ≤ d) (hh : Stability.H81)
    (rep : ∀ A, 1 ≤ A → Filler.Repetition d Stability.potentialCount A) : Filler.Bound d := by
  obtain ⟨J,loc⟩ := Exterior.section3IMS hd
  exact filler_from_trials hd hh loc (rep _ (loc.1.trans (le_max_left _ _)))

end Packing
