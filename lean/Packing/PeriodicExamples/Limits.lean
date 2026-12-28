-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Packing.Core
public import Packing.PeriodicExamples.Overlap

@[expose] public noncomputable section
open MeasureTheory Bornology Filter Set Topology
open scoped Pointwise
namespace Packing.Periodic

open Classical
variable {n r m : ℕ} {U : Set (X (n+r))} {B : Set (X n)}
  {P : Fin m → Set (X (n+r))} {b : Basis r} {c R : ℝ} {s : Finset (Label m b)}

/-- The total volume counts copies with multiplicity. -/
lemma family_total (P : Fin m → Set (X (n+r))) (b : Basis r) (R a : ℝ) :
    totVol (family P (block m b R a)) = ((points b R a).card : ℝ) * totVol P := by
  simp only [totVol, family, copyAt, shift_vol]
  exact (sum_label _ (fun p => vol (P p.1))).trans (sum_block m b R a (fun i => vol (P i)))

lemma Motif.block_overlap (h : Motif U B P c) (b : Basis r) (R a : ℝ) :
    overlap (family P (block m b R a)) ⊥ ≤ overlap P (periods n b) := by
  by_cases hp : (points b R a).card = 0
  · rw [overlap, family_total, hp, Nat.cast_zero, zero_mul, div_zero]
    exact overlap_nonneg _ _
  have hc : ((points b R a).card : ℝ) ≠ 0 := by exact_mod_cast hp
  rw [overlap, family_total]
  apply (div_le_div_of_nonneg_right
    (h.numerator_le (b := b) (R := R) (a := a) (Finset.Subset.refl _))
    (mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg))).trans_eq
  rw [mul_div_mul_left _ _ hc]
  rfl

/-- With only one representative, every finite selection satisfies the periodic bound. -/
lemma Motif.single_overlap {P : Fin 1 → Set (X (n+r))} (h : Motif U B P c)
    (s : Finset (Label 1 b)) : overlap (family P s) ⊥ ≤ overlap P (periods n b) := by
  have he (i : Fin 1) : i = 0 := Subsingleton.elim _ _
  have hsum : numerator P s ≤ (s.card : ℝ) * weight P b 0 := by
    calc
      _ ≤ ∑ _ : Fin s.card, weight P b 0 :=
        Finset.sum_le_sum fun i _ => by simpa only [he (label s i).1] using h.vol_affected_le s i
      _ = _ := by simp
  have ht : totVol (family P s) = (s.card : ℝ) * vol (P 0) := by
    simp [totVol,family,copyAt,shift_vol,he]
  by_cases hs : s.card = 0
  · rw [overlap, ht, show (s.card : ℝ) = 0 by exact_mod_cast hs,zero_mul,div_zero]
    exact overlap_nonneg _ _
  have hn : (s.card : ℝ) ≠ 0 := by exact_mod_cast hs
  rw [overlap,ht]
  apply (div_le_div_of_nonneg_right hsum
    (mul_nonneg (Nat.cast_nonneg _) (show 0 ≤ vol (P 0) from ENNReal.toReal_nonneg))).trans_eq
  rw [mul_div_mul_left _ _ hn]
  simp [overlap,totVol,weight]

lemma block_card (m : ℕ) (b : Basis r) (R a : ℝ) :
    ((block m b R a).card : ℝ) = (points b R a).card * (m : ℝ) := by
  simp [block, mul_comm]

lemma block_limit (m : ℕ) (b : Basis r) (a : ℝ) :
    Tendsto (fun R : ℝ => ((block m b R a).card : ℝ) / R^r) atTop
      (𝓝 ((m : ℝ) / covol b)) := by
  simpa only [block_card, mul_div_right_comm, one_div, inv_mul_eq_div] using
    (count_limit b a).mul_const (m : ℝ)

lemma Motif.count_contained (h : Motif U B P c) (b : Basis r) :
    Tendsto (fun R : ℝ => ((contained B P b R c).card : ℝ) / R^r) atTop
      (𝓝 ((m : ℝ) / covol b)) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (block_limit m b c) (block_limit m b (-c))
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    exact div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (Finset.card_le_card (h.block_subset b R))) (pow_pos hR r).le
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    exact div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))) (pow_pos hR r).le

def density (U : Set (X (n+r))) (B : Set (X n)) (m : ℕ) (b : Basis r) :=
  (m : ℝ) * vol U / (covol b * vol B)

lemma density_of_count {M : ℝ → ℕ}
    (hM : Tendsto (fun R : ℝ => (M R : ℝ) / R^r) atTop (𝓝 ((m : ℝ) / covol b)))
    (U : Set (X (n+r))) (B : Set (X n)) :
    Tendsto (fun R : ℝ => (M R : ℝ) * vol U / (R^r * vol B)) atTop (𝓝 (density U B m b)) := by
  simpa only [density, div_mul_eq_div_div, mul_div_right_comm] using
    (hM.mul_const (vol U)).div_const (vol B)

/-- Take every translate that fits in the product box. -/
theorem Motif.density_limit (h : Motif U B P c) (b : Basis r) :
    Tendsto (fun R : ℝ => ((contained B P b R c).card : ℝ) * vol U / (R^r * vol B))
      atTop (𝓝 (density U B m b)) :=
  density_of_count (h.count_contained b) U B

lemma weighted_limit (b : Basis r) (a v : ℝ) :
    Tendsto (fun R : ℝ => ((points b R a).card : ℝ) * v / R^r) atTop (𝓝 (v / covol b)) := by
  simpa only [mul_div_right_comm, one_div, inv_mul_eq_div] using (count_limit b a).mul_const v

lemma Motif.numerator_limit (h : Motif U B P c) (b : Basis r) :
    Tendsto (fun R : ℝ => numerator P (contained B P b R c) / R^r) atTop
      (𝓝 ((∑ i, weight P b i) / covol b)) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (weighted_limit b (3*c) _) (weighted_limit b (-c) _)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    exact div_le_div_of_nonneg_right (h.le_numerator b R) (pow_pos hR r).le
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    exact div_le_div_of_nonneg_right (h.numerator_le (Finset.filter_subset _ _)) (pow_pos hR r).le

lemma Motif.total_limit (h : Motif U B P c) (b : Basis r) :
    Tendsto (fun R : ℝ => totVol (family P (contained B P b R c)) / R^r) atTop
      (𝓝 (totVol P / covol b)) := by
  have he (R : ℝ) := (h.copies_of_subset (b := b) (R := R) (Finset.Subset.refl _)).total h.op
  simp only [he, h.reps.total h.op, mul_div_right_comm]
  exact (h.count_contained b).mul_const (vol U)

/-- The overlap of all contained copies tends to the periodic fraction, including for
several representatives, whose end effects can have either sign. -/
theorem Motif.overlap_limit (h : Motif U B P c) (b : Basis r) (hm : 0 < m) :
    Tendsto (fun R : ℝ => overlap (family P (contained B P b R c)) ⊥) atTop
      (𝓝 (overlap P (periods n b))) := by
  have hp : 0 < totVol P := by
    rw [h.reps.total h.op]
    exact mul_pos (by positivity) (vol_pos h.op h.bd h.ne)
  have ht := (h.numerator_limit b).div (h.total_limit b) (div_pos hp (covol_pos b)).ne'
  rw [div_div_div_cancel_right₀ (covol_pos b).ne'] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  rw [Pi.div_apply, div_div_div_cancel_right₀ (pow_pos hR r).ne']
  rfl

end Packing.Periodic
