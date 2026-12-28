-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Packing.Core

@[expose] public noncomputable section
open MeasureTheory Bornology Filter Set Topology
open scoped Function
namespace Packing

namespace Lines

/-- At frequency radius s, G is the continuous piecewise affine field with a weak
divergence g. The remainder H − G need only have small squared integral. -/
def Decomposition {d : ℕ} (H : X d → X d) (B : ℝ) : Prop :=
  Integrable H ∧ MemLp H 2 ∧
  ∀ s : ℝ, 0 < s → ∃ (G : X d → X d) (g : X d → ℝ),
    Integrable G ∧ MemLp G 2 ∧ Integrable g ∧ MemLp g 2 ∧
    (∀ φ : X d → ℂ, ContDiff ℝ 1 φ →
      (∫ x, fderiv ℝ φ x (G x)) = -(∫ x, g x • φ x)) ∧
    (∫ x, ‖H x - G x‖^2) ≤ B / s ∧ (∫ x, (g x)^2) ≤ s*B

end Lines
end Packing
