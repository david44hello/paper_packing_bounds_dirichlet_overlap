-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Pack small balls and integrate multiplicity to pay for all local support cubes.
module
public import Packing.Core
public import Packing.Filler.Cover

@[expose] public noncomputable section
open MeasureTheory Set
namespace Packing.Filler

open Metric
open scoped Function

variable {d n : ℕ} {T : Set (X d)} {b δ A : ℝ}

/-- Volume of the small balls in the maximal separated family at unit scale. -/
def ballCost (d : ℕ) (δ : ℝ) := vol (ball (0 : X d) δ)

theorem ballCost_pos (d : ℕ) (hδ : 0 < δ) : 0 < ballCost d δ :=
  ENNReal.toReal_pos (measure_ball_pos volume _ hδ).ne' measure_ball_lt_top.ne

theorem ball_scale (x : X d) (hb : 0 < b) (δ : ℝ) :
    vol (ball x (b * δ)) = b ^ d * ballCost d δ := by
  unfold ballCost vol
  rw [Measure.addHaar_ball_mul_of_pos _ x hb, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)]
  simp [X, HeatDomain.Space]

private theorem packing_cost (hT : volume T ≠ ⊤) (hb : 0 < b)
    (c : Fin n → X d) (hc : ∀ i, ball (c i) (b * δ) ⊆ T)
    (hs : Pairwise fun i j => 2 * (b * δ) ≤ dist (c i) (c j)) :
    b ^ d * ballCost d δ * n ≤ vol T := by
  let B := fun i => ball (c i) (b * δ)
  have hh : Pairwise (Disjoint on B) := fun _ _ hij =>
    ball_disjoint_ball (by rw [← two_mul]; exact hs hij)
  have hU : (⋃ i, B i) ⊆ T := iUnion_subset hc
  have h := (measureReal_iUnion_fintype (μ := volume) hh
    (fun _ => measurableSet_ball) (fun _ => measure_ball_lt_top.ne)).symm.trans_le
      (measureReal_mono hU hT)
  change (∑ i, vol (ball (c i) (b * δ))) ≤ vol T at h
  simpa only [ball_scale _ hb, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_comm (n : ℝ)] using h

/-- No regularity of the set of centers is required. The support itself
can be chosen only up to a null set. -/
theorem support_packing (hT : volume T ≠ ⊤) (hb : 0 < b)
    (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4) :
    ∃ k : ℕ, b ^ d * ballCost d δ * k ≤ vol T ∧
      ∃ c : Fin k → X d, ∀ x : X d, ball x (b * δ) ⊆ T →
        ∃ i, ∀ j, |x j - c i j| ≤ b / 2 := by
  let r := b * δ
  let sizes : Set ℕ := {k | ∃ c : Fin k → X d,
    (∀ i, ball (c i) r ⊆ T) ∧ Pairwise (fun i j => 2 * r ≤ dist (c i) (c j))}
  have hn : sizes.Nonempty :=
    ⟨0, Fin.elim0, fun i => Fin.elim0 i, fun {i} => Fin.elim0 i⟩
  have hp := ballCost_pos d hδ
  have hu : BddAbove sizes := by
    obtain ⟨N, hN⟩ := exists_nat_gt (vol T / (b ^ d * ballCost d δ))
    refine ⟨N, ?_⟩
    rintro k ⟨c, hc, hs⟩
    have h := packing_cost hT hb (δ := δ) c hc hs
    exact Nat.cast_le (α := ℝ) |>.mp
      (((le_div_iff₀' (by positivity : 0 < b ^ d * ballCost d δ)).mpr h).trans hN.le)
  obtain ⟨c, hc, hs⟩ := Nat.sSup_mem hn hu
  refine ⟨sSup sizes, packing_cost hT hb c hc hs, c, ?_⟩
  intro x hx
  have hnear : ∃ i, dist x (c i) < 2 * r := by
    by_contra! hfar
    have hi : sSup sizes + 1 ∈ sizes := by
      refine ⟨Fin.cons x c, ?_, pairwise_fin_succ_iff.mpr ⟨?_, ?_, ?_⟩⟩
      · intro i
        cases i using Fin.cases with
        | zero => simpa using hx
        | succ j => simpa using hc j
      · intro i
        simpa [dist_comm] using hfar i
      · intro i
        simpa using hfar i
      · intro i j hij
        simpa using hs hij
    exact (Nat.not_succ_le_self _ (le_csSup hu hi))
  obtain ⟨i, hi⟩ := hnear
  refine ⟨i, ?_⟩
  intro j
  have hh : |x j - c i j| ≤ dist x (c i) := by
    rw [dist_eq_norm, ← Real.norm_eq_abs]
    exact PiLp.norm_apply_le (x - c i) j
  unfold r at hi
  nlinarith

/-- Integrate a pointwise multiplicity bound over the transition region. -/
theorem volume_overlap {V : Fin n → Set (X d)} (hV : ∀ i, MeasurableSet (V i))
    (hm : Multiplicity V A) (hT : volume T ≠ ⊤) :
    (∑ i, vol (T ∩ V i)) ≤ A * vol T := by
  let f := fun i => (V i).indicator (fun _ => (1 : ℝ))
  have hi (i) : IntegrableOn (f i) T :=
    (integrableOn_const (C := (1 : ℝ)) hT).indicator (hV i)
  have he (i) : vol (T ∩ V i) = ∫ x in T, f i x := by
    unfold f
    rw [integral_indicator (hV i), Measure.restrict_restrict (hV i), inter_comm]
    simp [vol, measureReal_def]
  simp_rw [he]
  rw [← integral_finsetSum _ (fun i _ => hi i)]
  have h := integral_mono (integrable_finsetSum _ fun i _ => hi i)
    (integrableOn_const (C := A) hT) hm
  simpa [f, setIntegral_const, vol, measureReal_def, mul_comm] using h

end Packing.Filler
