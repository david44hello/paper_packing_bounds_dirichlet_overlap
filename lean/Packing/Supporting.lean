-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Packing.StabilityResult
public import Packing.ClosedBand
public import Packing.Shell

@[expose] public section
open MeasureTheory Module
namespace Packing.Paper
variable {d : ℕ}

open Shell in
/-- Lemma 2.2. The two counted lists exist on all nested bounded open sets.
Every such pair satisfies both estimates on the orthogonally restricted space. -/
theorem lemma_2_2 (hd : 2 ≤ d) {F S : Set (X d)}
    (hf : IsOpen F) (hs : IsOpen S) (hb : Bornology.IsBounded S) (hfs : F ⊆ S)
    {t : ℝ} (ht : 0 < t) (ht' : t < 1/32) :
    Nonempty (Modes F S t) ∧ ∀ M : Modes F S t,
      let T := fun v => transform S (M.first (M.includeTrial v))
      (∀ {k : ℕ} (v : Fin k → Trial M.k), Orthonormal ℂ v →
        ∑ i, (∫ q, ramp t q * power (T (v i)) q) ≤ deficit S (1-t)) ∧
      ∃ W : Submodule ℂ (Trial M.k),
        (M.k : ℝ) ≤ deficit S (1-t) / t + finrank ℂ W ∧
        ∀ v ∈ W, ‖v‖^2 / 2 ≤ (∫ q in band d t, power (T v) q) ∧
          (∫ q, weight t q * power (T v) q) ≤ 5 * ‖v‖^2 := by
  obtain ⟨M,_⟩ := domain_modes hd hf (hb.subset hfs) hs hb hfs t
  exact ⟨⟨M.toModes hs hb⟩,Shell.lemma_2_2 hd hs hb ht ht'⟩

open Stability in
/-- Lemma 3.2. The admissible cutoffs exist and every such choice gives
the same positive gain coefficient, given the real phase comparison.
The gain vanishes when the average of the field is zero. -/
theorem lemma_3_2 (hd : 2 ≤ d) (ht : PhaseCosts.Realify.RealTransfer) :
    (∃ κ : Cutoffs, 4 * variation κ ≤ 1/4) ∧
    ∃ c : ℝ, 0 < c ∧ ∀ κ : Cutoffs, 4 * variation κ ≤ 1/4 → Soft d κ c := by
  have h₀ := traceFloor_pos (d := d) (by omega)
  refine ⟨SmoothCutoff.choose 4 (by norm_num),traceFloor d / (4 * Real.pi),by positivity,?_⟩
  exact fun κ hκ => Stability.lemma_3_2 hd
    (Packing.PhaseCosts.phaseCosts_four (Packing.PhaseCosts.hermitian_transfer ht) hd κ) hκ

open Stability in
/-- Lemma 3.3. Given real transfer and a fixed admissible cutoff, the strict
index bound for every potential bound omits modes whose squared wave number
differs from one by less than b. -/
theorem lemma_3_3 (hd : 2 ≤ d) (ht : PhaseCosts.Realify.RealTransfer) :
    ∃ c : ℝ, 0 < c ∧ ∀ κ : Cutoffs, 4 * variation κ ≤ 1/4 →
      ∃ δ : ℝ, 0 < δ ∧ Signed d κ c δ := by
  have h₀ := traceFloor_pos (d := d) (by omega)
  refine ⟨traceFloor d / (4 * Real.pi) / 4,by positivity,?_⟩
  exact fun κ hκ => signed_from_phase hd
    (Packing.PhaseCosts.phaseCosts_four (Packing.PhaseCosts.hermitian_transfer ht) hd κ) hκ

end Packing.Paper
