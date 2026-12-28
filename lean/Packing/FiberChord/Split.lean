-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - The exact coefficient split into the remainder and the scalar divergence.
module
public import Packing.Core
public import Packing.FiberChord.Coefficients

@[expose] public noncomputable section
open MeasureTheory Set Filter
open scoped RealInnerProductSpace ContDiff
namespace Packing.FiberChord
open Packing.Product
variable {n r m : ℕ} {P : Drum n r} {C : ℝ}

local instance splitMeasure : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance splitProb : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

namespace Cut
variable {H : X (n+r) → X (n+r)} {B t : ℝ} (D : Cut P H B t)

/-- Subtract the two lifted fields at the level of their Fourier coefficients.
The weak identity is applied before squaring, on almost every base slice. -/
theorem split (hH : MemLp (ver n r ∘ H) 2) (hoff : ∀ z ∉ P.F, H z = 0)
    (A : BaseSystem P C) (j : Fin r) (l : Lattice r) :
    ∀ᵐ x ∂volume.restrict P.base,
      fcoeff P (A.lift (restrictField P hH)).h l x =
        fcoeff P (A.lift (D.remField hH)).h l x +
          UnitAddTorus.mFourierCoeff ((A.lift (D.scalarField j)).h x j) l := by
  let f := (A.lift (restrictField P hH)).h
  let d := (A.lift (D.remField hH)).h
  let a := (A.lift (D.scalarField j)).h
  have hf := lift_raw A hH (by intro z hz; simp [hoff z hz])
  have hd := lift_raw A (D.rem_mem hH) (by intro z hz; simp [hoff z hz,(D.off z hz).1])
  filter_upwards [hf, hd, D.scalar_raw A j, D.weak_cell l] with x hx hy ha he
  change fcoeff P f l x = fcoeff P d l x + UnitAddTorus.mFourierCoeff (a x j) l
  have h₁ := weighted_integral P l f x
  have h₂ := weighted_integral P l d x
  rw [← sub_eq_iff_eq_add', ← h₁.2, ← h₂.2, ← integral_sub h₁.1 h₂.1,
    UnitAddTorus.integral_preimage _ (fun _ => 0),
    UnitAddTorus.mFourierCoeff_eq_integral _ _ (fun _ => 0)]
  have hcell : {y : Fin r → ℝ | ∀ i, y i ∈ Ioc 0 (0 + 1)} = cell (0 : Lattice r) := by
    simp [cell]
  rw [hcell]
  refine Eq.trans ?_ (he.trans ?_)
  · apply integral_congr_ae
    filter_upwards [hx,hy] with y hv hw
    rw [left, char_pull, phase_apply, weighted, weighted, ← Finset.sum_sub_distrib,
      ← Finset.sum_neg_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change _ * (_ * (A.lift (restrictField P hH)).h x i (fun j => y j)) -
      _ * (_ * (A.lift (restrictField P (D.rem_mem hH))).h x i (fun j => y j)) = _
    rw [hv, hw]
    simp only [Pi.sub_apply,Function.comp_apply, PiLp.sub_apply, ver_apply]
    push_cast
    ring
  · apply integral_congr_ae
    filter_upwards [ha] with y h
    simp only [right, char_pull, a, h, smul_eq_mul]

end Cut
end Packing.FiberChord
