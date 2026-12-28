-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Exterior modes at a lower energy, Theorem 6.1.
module
public import Packing.Core
public import Packing.Stability.Counts
public import Packing.Filler.Match
public import Packing.Filler.Rescale
public import Packing.Filler.Statement
public import Packing.Filler.Localization
public import Packing.Filler.Sum

@[expose] public noncomputable section
open MeasureTheory Set
namespace Packing.Filler

/-- Theorem 6.1 from the support cover, periodic inputs,
and the strict lower count of the paper on Riesz means, version 2. Use Stability.potentialCount for D. -/
theorem of_cover {d : ℕ} (hd : 2 ≤ d) (hh : H81) {D : Count d} {A : ℝ}
    (hc : Section3Cover d D A) (hp : PeriodicTrials d D A) : Bound d := by
  obtain ⟨ha, cover⟩ := hc
  have ha0 : 0 < A := by linarith
  obtain ⟨γ, hg, hg', hsmall⟩ := choose_gap hd ha
  obtain ⟨C, H, hC, hH, cell⟩ := cell_estimate hd hh hp hg hg'
  obtain ⟨W, hW, hw⟩ := choose_width hd hH
  let B := max (heatCost d A C H * W) (fieldCost C γ * A)
  have hheat := heatCost_pos d ha hC H
  have h1 : heatCost d A C H * W ≤ B := le_max_left _ _
  have h2 : fieldCost C γ * A ≤ B := le_max_right _ _
  refine ⟨1 / 2, B, by norm_num, (mul_pos hheat hW).trans_le h1, ?_⟩
  intro m F S P e ho hb hs hsb hfs hv hpieces t ht ht'
  obtain ⟨K, hK, hwidth, hslow, hk, he⟩ := hw t ht ht'
  obtain ⟨n, Z, hz⟩ := cover ho hs hsb hfs hv _ hwidth
  refine (sum_cells hd hz ha ho hb hs hpieces hC hg hg' hsmall cell ht ht' hK hwidth hk he).trans ?_
  have hsl : 0 ≤ slow d t := nonneg_of_mul_nonneg_right
    (show 0 ≤ W * slow d t by linarith) hW
  apply add_le_add
  · apply add_le_add le_rfl
    apply mul_le_mul_of_nonneg_right _ (loss_nonneg _)
    exact (mul_le_mul_of_nonneg_left hslow hheat.le).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h1 hsl)
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 ht.le)
      (charge_nonneg F P e ht ht')

/-- Theorem 6.1 conditional on the width-dependent §3 localization, the periodic
trial construction, §2 continuous angular estimates, the periodic divergence
representations of §§2,4 and the strict lower count of the paper on Riesz means, version 2. -/
theorem theorem_6_1 {d : ℕ} (hd : 2 ≤ d) (hh : H81) {D : Count d} {A : ℝ}
    (hloc : Section3IMS d D A) (hr : Repetition d D (coverCost d A))
    (ht : TorsionField d) (hb : ChordField d) (ha : Comparison.Section2 d) : Bound d :=
  of_cover hd hh (section3_cover hloc)
    (periodic_trials hd hr ht hb (periodic_angular (Comparison.discrete ha)))

/-- With the continuous estimates discharged by Packing.Shell.Angular. -/
theorem with_shell {d : ℕ} (hd : 2 ≤ d) (hh : H81) {D : Count d} {A : ℝ}
    (hloc : Section3IMS d D A) (hr : Repetition d D (coverCost d A))
    (ht : TorsionField d) (hb : ChordField d) : Bound d :=
  theorem_6_1 hd hh hloc hr ht hb (section2 hd)

/-- Specialization to the shared §3 definitions. -/
theorem with_shared_inputs {d : ℕ} (hd : 2 ≤ d) (hh : Stability.H81) {A : ℝ}
    (hloc : Section3IMS d Stability.potentialCount A)
    (hr : Repetition d Stability.potentialCount (coverCost d A))
    (ht : TorsionField d) (hb : ChordField d) : Bound d :=
  with_shell hd hh hloc hr ht hb

end Packing.Filler
