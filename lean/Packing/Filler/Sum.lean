-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Bound both local costs by their original integrals and sum all contributions.
module
public import Packing.Core
public import Packing.Filler.Torsion
public import Packing.Filler.Chord

@[expose] public noncomputable section
open MeasureTheory Set
namespace Packing.Filler

variable {d m n K : ℕ} {F S : Set (X d)} {D : Count d} {A b t γ C H : ℝ}
  {Z : Fin n → Cell d} {P : Fin m → Set (X d)} {e : Fin m → X d}

theorem Cover.charges (hd : 2 ≤ d) (h : Cover D F S Z A b)
    (ha : 1 ≤ A) (ho : IsOpen F) (hb : Bornology.IsBounded F)
    (hp : pieces F P e) (ht : 0 < t) (ht' : t < 1 / 32) :
    (∑ i, charge t (Z i).U (restricted P (Z i).U) e) ≤ A * charge t F P e := by
  have hT := Variational.sum_torsion (by omega : 1 ≤ d) ho hb h.inside h.multiplicity
    (by linarith)
  have hB := sum_chords hp (fun i => (h.valid i).op) h.multiplicity
  obtain ⟨hψ, hH⟩ := rates_nonneg d ht ht'
  unfold charge
  rw [mul_min_of_nonneg _ _ (by linarith : 0 ≤ A)]
  apply le_min
  · refine le_trans (Finset.sum_le_sum fun i _ => min_le_left _ _) ?_
    rw [← Finset.mul_sum, mul_left_comm A]
    exact mul_le_mul_of_nonneg_left hT hψ
  · refine le_trans (Finset.sum_le_sum fun i _ => min_le_right _ _) ?_
    rw [← Finset.mul_sum, mul_left_comm A]
    exact mul_le_mul_of_nonneg_left hB hH

def heatCost (d : ℕ) (A C H : ℝ) :=
  (2 * L d + lowerCost d + 3 + errCost C H) * A

theorem heatCost_pos (d : ℕ) (ha : 1 ≤ A) (hc : 0 < C) (H : ℝ) :
    0 < heatCost d A C H := by
  have hl := L_pos d
  have ha' : 0 < A := by linarith
  unfold heatCost lowerCost errCost
  positivity

theorem sum_cells (hd : 2 ≤ d) (h : Cover D F S Z A (width d K)) (ha : 1 ≤ A)
    (ho : IsOpen F) (hb : Bornology.IsBounded F) (hs : IsOpen S) (hp : pieces F P e)
    (hc : 0 < C) (hg : 0 < γ) (hg' : γ < 1 / 4)
    (hsmall : (d : ℝ) / 2 * γ * A ≤ 1 / 2) (hcell : CellEstimate D A C H γ)
    (ht : 0 < t) (ht' : t < 1 / 32)
    (hK : 1 ≤ K) (hw : 1 ≤ width d K) (hk : H * width d K ≤ K)
    (he : err H (width d K) K ^ 2 * Real.log (2 / t) ≤ 4) :
    N F 1 ≤ L d * vol S * (1 - 1 / 2 * t) +
      heatCost d A C H * width d K * loss S + fieldCost C γ * A * t * charge t F P e := by
  have hi (i : Fin n) := hcell K hK hw hk (Z i) (restricted P (Z i).U) e (h.valid i)
    (restrict_pieces hp (h.valid i).op (h.inside i)) t ht ht' he
  have hz := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hi i)
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hz
  have hl := L_pos d
  have h0 := h.leading hd hs ha hw hg hg' hsmall ht ht'
  have h1 := mul_le_mul_of_nonneg_left (h.volumes hs).2.2
    (show 0 ≤ lowerCost d by unfold lowerCost; positivity)
  obtain ⟨h2, hcost⟩ := h.taylor hd hK hw
  have h3 := mul_le_mul_of_nonneg_left hcost
    (show 0 ≤ errCost C H by unfold errCost; positivity)
  have h4 := mul_le_mul_of_nonneg_left (h.charges hd ha ho hb hp ht ht')
    (show 0 ≤ fieldCost C γ * t by unfold fieldCost; positivity)
  unfold heatCost
  linarith only [hz, h.keep, h0, h1, h2, h3, h4]

theorem choose_gap (hd : 2 ≤ d) (ha : 1 ≤ A) :
    ∃ γ : ℝ, 0 < γ ∧ γ < 1 / 4 ∧ (d : ℝ) / 2 * γ * A ≤ 1 / 2 := by
  have ha' : 0 < A := by linarith
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  refine ⟨1 / (4 * d * A), by positivity, ?_, ?_⟩
  · rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  · field_simp
    linarith

end Packing.Filler
