-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Packing.Stability
public import Packing.DoubleShell

@[expose] public noncomputable section
open MeasureTheory Bornology Filter Set Topology
open scoped Function
namespace Packing

namespace Stability
variable {d : ℕ} {κ : Cutoffs} {A B : ℝ}

/-- Widening the common constant preserves each term of the trial budget. -/
theorem Repetition.mono (h : Repetition d κ A) (hle : A ≤ B) : Repetition d κ B := by
  intro F S enc cube M hM U hU b δ ε hb hδ hε
  refine (h enc cube hM hU b δ ε hb hδ hε).mono ?_
  rintro R ⟨n,k,⟨p⟩⟩
  refine ⟨n,k,⟨{p with rank := ?_, row := ?_, rows := ?_}⟩⟩
  · exact p.rank.trans (add_le_add (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right hle hb.1.le)) le_rfl)
  · intro x
    exact (p.row x).trans (add_le_add (mul_le_mul_of_nonneg_right hle (sq_nonneg _)) le_rfl)
  · obtain ⟨r,⟨rows⟩⟩ := p.rows
    exact ⟨r,⟨{rows with parseval := fun T => (rows.parseval T).trans (mul_le_mul_of_nonneg_right hle enc.z_mem.1)}⟩⟩

theorem stability_of_trials (hd : 2 ≤ d) (hh : H81) (hA : 0 < A)
    (hslow : A * variation κ ≤ 1/4) (phase : PhaseCosts d κ A)
    (hfactor : Fourier.Factors d κ) (rep : Repetition d κ B)
    (loc : Localization d) : Bound d := by
  obtain ⟨K,hK,hB,hbands,hfar,hangular⟩ := DoubleShell.exists_shellVolume_ge hd B
  exact theorem_3_1 hd hh ⟨κ,A,K,hA,hK,hslow,phase,hfactor,hbands,hfar,hangular,rep.mono hB⟩ loc

end Stability
end Packing
