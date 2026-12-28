-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Packing.Cubes

@[expose] public noncomputable section
open MeasureTheory Bornology Filter Set Topology
open scoped Function
namespace Packing

variable {d : ℕ}

def LossScaling (d : ℕ) : Prop :=
  ∀ {U : Set (X d)}, IsOpen U → IsBounded U → ∀ {k : ℝ}, 0 < k →
    loss (dilate k U) = k^d * HeatDomain.loss U (1 / k^2)

/-- Dilation and the spectral measure of the constant vector give sublinear relative loss. -/
theorem large_cube_loss (hd : 2 ≤ d) (hscale : LossScaling d) :
    Tendsto (fun R => loss (cube d R) / R^d) atTop (𝓝 0) := by
  have hs : Tendsto (fun R : ℝ => 1 / R^2) atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · exact tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide))
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
      exact div_pos one_pos (sq_pos_of_pos hR)
  apply ((loss_tends_zero (by omega : 1 ≤ d) (cube_open d 1) (cube_bounded d 1)
    (cube_nonempty d one_pos)).comp hs).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
  have h := hscale (cube_open d 1) (cube_bounded d 1) hR
  rw [cube_dilate d hR, mul_one] at h
  rw [h,mul_div_cancel_left₀ _ (pow_pos hR d).ne']
  rfl

end Packing
