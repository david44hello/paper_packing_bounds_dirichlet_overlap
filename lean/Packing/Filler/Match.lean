-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Connect the explicit continuous angular hypothesis to the standard estimates proved in Packing.Shell.
module
public import Packing.Core
public import Packing.Shell.Angular
public import Packing.Filler.Rescale

@[expose] public noncomputable section
open MeasureTheory Set
namespace Packing.Filler

/-- Identify the continuous inputs with the ordinary §2 estimates. The
coefficient eight is shared across the three bounds. -/
theorem section2 {d : ℕ} (hd : 2 ≤ d) : Comparison.Section2 d := by
  have hC := Shell.angularConst_pos d
  refine ⟨8 * Shell.angularConst d, by positivity, ?_⟩
  intro t ht ht' ξ
  refine ⟨(Shell.J_trivial hd ht ht' ξ).trans ?_, Shell.J_uniform hd ht ht' ξ, ?_⟩
  · gcongr
    linarith
  · intro hx hx'
    refine (Shell.J_near' hd ht ht' hx hx').trans ?_
    have hl := zero_lt_one.trans_le (Shell.ell_ge ht ht')
    change Shell.angularConst d * t * (if d = 2 then Real.sqrt (t / ‖ξ‖) else
        t / ‖ξ‖ * Shell.ell t) ≤ 8 * Shell.angularConst d * t *
        (if d = 2 then Real.sqrt (t / ‖ξ‖) else t / ‖ξ‖ * Shell.ell t)
    apply mul_le_mul_of_nonneg_right _ (by split <;> positivity)
    exact mul_le_mul_of_nonneg_right (by linarith) ht.le

end Packing.Filler
