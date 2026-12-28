-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Section 3. Stability of the enclosing count.
module
public import Packing.Stability.Trials
public import Packing.Stability.Angular
public import Packing.Stability.FreeTrace
public import Packing.Stability.Gram
public import Packing.Stability.Filling

@[expose] public noncomputable section
open Set Filter
namespace Packing.Stability
variable {d : ℕ}

/-- Estimates for the cube in Section 3, assembled in StabilityBridge and StabilityResult.
All constants here precede the quantifier over potential bounds. -/
structure TorusSteps (d : ℕ) where
  κ : Cutoffs
  A : ℝ
  K : ℝ
  phaseConstant : 0 < A
  trialConstant : 0 < K
  slow : A * variation κ ≤ 1/4
  phase : PhaseCosts d κ A
  factors : Fourier.Factors d κ
  enoughBands : 1 + (Real.log 2)⁻¹ ≤ K
  enoughFar : Dyadic.farCost d ≤ K
  angular : Dyadic.ShellVolume d K
  trials : Repetition d κ K

/-- Lemma 3.2, conditional only on the analytic phase costs for the chosen
cutoffs. The two transverse trace estimates are proved in FreeTrace. -/
theorem lemma_3_2 {κ : Cutoffs} {A : ℝ} (hd : 2 ≤ d) (hp : PhaseCosts d κ A)
    (hk : A * variation κ ≤ 1/4) : Soft d κ (traceFloor d / (4 * Real.pi)) := by
  have hd' : 1 ≤ d := by omega
  exact soft_of_trace (traceFloor_pos hd') (FreeTrace.limits hd' κ) hp hk

/-- Lemma 3.3, conditional on phase costs and the finite-mode Fourier factors.
The proof includes the Schur comparison and radial sums. -/
theorem lemma_3_3 {κ : Cutoffs} {A : ℝ} (hd : 2 ≤ d) (hp : PhaseCosts d κ A)
    (hk : A * variation κ ≤ 1/4) (hfactors : Fourier.Factors d κ) :
    ∃ δ : ℝ, 0 < δ ∧ Signed d κ (traceFloor d / (4 * Real.pi) / 4) δ := by
  have hd' : 1 ≤ d := by omega
  have hf := full_estimate (traceFloor_pos hd') (FreeTrace.limits hd' κ) hp hk
  have ha : 0 < traceFloor d / (4 * Real.pi) := div_pos (traceFloor_pos hd') (by positivity)
  obtain ⟨H,hH,hsums⟩ := Radial.sums hd' κ
  exact signed_of_costs ha hH hf (block_costs (Fourier.compression hfactors) hsums)

theorem TorusSteps.cubes (p : TorusSteps d) (hd : 2 ≤ d) : CubeBound d := by
  obtain ⟨δ,hδ,hs⟩ := lemma_3_3 hd p.phase p.slow p.factors
  have := traceFloor_pos (show 1 ≤ d by omega)
  refine cube_bound (by positivity) hδ p.trialConstant Dyadic.ratio_mem ?_ hs p.trials
  intro b hb
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (b/5)⁻¹] with R hr hR
  have h1 := inv_anti₀ (inv_pos.mpr (div_pos hb.1 (by norm_num : (0:ℝ) < 5))) hR
  rw [inv_inv] at h1
  have hg := Dyadic.angular_of_volume p.angular hb (zero_lt_one.trans_le hr) h1
  exact Dyadic.cell_bounds hb (Dyadic.geometry p.enoughBands p.enoughFar hb hr
    (by linarith [hb.1]) hg)

/-- Theorem 3.1, conditional on the listed analytic steps in the packing paper and
the strict lower count in the paper on Riesz means, version 2, Theorem 8.1. -/
theorem theorem_3_1 (hd : 2 ≤ d) (hh : H81) (p : TorusSteps d)
    (loc : Localization d) : Bound d := by
  have h := quantitative_of_cubes hh hd loc (p.cubes hd)
  exact ⟨h, criterion hh hd h⟩

end Packing.Stability
