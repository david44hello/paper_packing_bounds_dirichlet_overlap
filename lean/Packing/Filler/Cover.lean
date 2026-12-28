-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Quantitative covering estimates needed at width b and the summed leading terms.
module
public import Packing.Core
public import Packing.Filler.Cell

@[expose] public noncomputable section
open MeasureTheory Set
namespace Packing.Filler

variable {d m n K : ℕ} {F S : Set (X d)} {D : Count d} {A b t γ : ℝ}
  {Z : Fin n → Cell d}

/-- Bounded overlap in indicator form. -/
def Multiplicity (U : Fin n → Set (X d)) (A : ℝ) :=
  ∀ x, (∑ i, (U i).indicator (fun _ => (1 : ℝ)) x) ≤ A

/-- The estimates needed from §3.6 at width b, with zero initial potential.
The support condition on cells and the last line record the *additional*
covering estimate in §6, not a consequence asserted of the unit-width estimate. -/
structure Cover (D : Count d) (F S : Set (X d)) (Z : Fin n → Cell d) (A b : ℝ) : Prop where
  valid : ∀ i, (Z i).Valid A b
  inside : ∀ i, (Z i).U ⊆ F
  multiplicity : Multiplicity (fun i => (Z i).U) A
  total : (∑ i, vol (Z i).Q) ≤ A * vol S
  collars : (∑ i, vol (S ∩ (Z i).Q)) ≤ vol S + A * b * loss S
  fill : (∑ i, |vol ((Z i).Q \ S) - vol (Z i).G|) + (∑ i, loss (Z i).G) ≤ A * b * loss S
  keep : N F 1 ≤ (∑ i, D (Z i).U 1 (Z i).W) + A * b * loss S
  cost : (∑ i, (Z i).mass) ≤ A * loss S / b
  supports : b ^ d * (∑ i, ((Z i).boxes : ℝ)) ≤ A * b * loss S

def Section3Cover (d : ℕ) (D : Count d) (A : ℝ) : Prop :=
  1 ≤ A ∧ ∀ {F S : Set (X d)}, IsOpen F → IsOpen S → Bornology.IsBounded S →
    F ⊆ S → 0 < vol S → ∀ b : ℝ, 1 ≤ b →
    ∃ n : ℕ, ∃ Z : Fin n → Cell d, Cover D F S Z A b

theorem Cover.volumes (h : Cover D F S Z A b) (ho : IsOpen S) :
    (∑ i, vol (Z i).G) ≤ A * vol S ∧
    (∑ i, vol (Z i).Q) - (∑ i, vol (Z i).G) ≤ vol S + 2 * A * b * loss S ∧
    (∑ i, loss (Z i).G) ≤ A * b * loss S := by
  have hf := h.fill
  have hn : 0 ≤ ∑ i, loss (Z i).G := Finset.sum_nonneg fun _ _ => loss_nonneg _
  have he : 0 ≤ ∑ i, |vol ((Z i).Q \ S) - vol (Z i).G| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨le_trans (Finset.sum_le_sum ?_) h.total, ?_, by linarith⟩
  · intro i _
    exact measureReal_mono (μ := volume) (h.valid i).sub (h.valid i).bounded.measure_lt_top.ne
  have hs : ∀ i, vol (Z i).Q - vol (Z i).G ≤
      vol (S ∩ (Z i).Q) + |vol ((Z i).Q \ S) - vol (Z i).G| := by
    intro i
    have hi : vol ((Z i).Q \ S) + vol ((Z i).Q ∩ S) = vol (Z i).Q :=
      measureReal_sdiff_add_inter (μ := volume) ho.measurableSet
        (h.valid i).bounded.measure_lt_top.ne
    rw [inter_comm] at hi
    linarith [le_abs_self (vol ((Z i).Q \ S) - vol (Z i).G)]
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hs i)
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib] at hh
  linarith only [h.collars, hh, hf, hn]

theorem Cover.taylor (hd : 2 ≤ d) (h : Cover D F S Z A (width d K))
    (hK : 1 ≤ K) (hb : 1 ≤ width d K) :
    (K : ℝ) ^ (d - 1) * (∑ i, ((Z i).boxes : ℝ)) ≤ A * width d K * loss S ∧
    width d K ^ 2 * (∑ i, (Z i).mass) ≤ A * width d K * loss S := by
  refine ⟨by rw [← width_pow hd hK]; exact h.supports, ?_⟩
  have hp : 0 < width d K := by linarith
  refine (mul_le_mul_of_nonneg_left h.cost (sq_nonneg _)).trans_eq ?_
  field_simp

/-- The leading Weyl terms. Only the sum of the differences Q-G must
approximate the enclosing volume. The sum of G itself need only be O(V). -/
theorem Cover.leading (hd : 2 ≤ d) (h : Cover D F S Z A b) (ho : IsOpen S)
    (ha : 1 ≤ A) (hb : 1 ≤ b) (hg : 0 < γ) (hg' : γ < 1 / 4)
    (hsmall : (d : ℝ) / 2 * γ * A ≤ 1 / 2) (ht : 0 < t) (ht' : t < 1 / 32) :
    density d (1 - t) * (∑ i, vol (Z i).Q) -
      density d (cutoff γ t) * (∑ i, vol (Z i).G) ≤
      L d * vol S * (1 - 1 / 2 * t) + 2 * L d * (A * b * loss S) := by
  have hl := L_pos d
  have hv : 0 ≤ vol S := ENNReal.toReal_nonneg
  have hloss := loss_nonneg S
  have hp : 1 ≤ (d : ℝ) / 2 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hx : 0 < 1 - t := by linarith
  have hy := cutoff_range hg hg' ht ht'
  have hgvol : 0 ≤ ∑ i, vol (Z i).G := Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  obtain ⟨hG, hQ, _⟩ := h.volumes ho
  have hgap : density d (1 - t) - density d (cutoff γ t) ≤ L d * (d / 2 : ℝ) * γ * t := by
    unfold density
    rw [← mul_sub]
    refine (mul_le_mul_of_nonneg_left
      (power_gap hp hx (by linarith) (by linarith [hy.1]) hy.2) hl.le).trans_eq ?_
    unfold cutoff
    ring
  have hpos : 0 ≤ density d (1 - t) := by unfold density; positivity
  have hden : density d (1 - t) ≤ L d * (1 - t) :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_self_of_le_one hx.le (by linarith) hp) hl.le
  have hab : 0 ≤ A * b * loss S := by positivity
  have h1 := (mul_le_mul_of_nonneg_left hQ hpos).trans
    (mul_le_mul_of_nonneg_right hden (by linarith))
  have h2 := (mul_le_mul_of_nonneg_right hgap hgvol).trans
    (mul_le_mul_of_nonneg_left hG (by positivity))
  have h3 := mul_le_mul_of_nonneg_right hsmall (show 0 ≤ L d * vol S * t by positivity)
  have h4 : 0 ≤ L d * t * (A * b * loss S) := by positivity
  linarith only [h1, h2, h3, h4]

def restricted (P : Fin m → Set (X d)) (U : Set (X d)) := fun j => P j ∩ U

theorem restrict_pieces {P : Fin m → Set (X d)} {e : Fin m → X d} (hp : pieces F P e)
    {U : Set (X d)} (ho : IsOpen U) (hs : U ⊆ F) :
    pieces U (restricted P U) e := by
  obtain ⟨hop, hdis, hun⟩ := hp
  refine ⟨fun j => ⟨(hop j).1.inter ho, (hop j).2.1.subset inter_subset_left, (hop j).2.2⟩,
    fun _ _ hij => (hdis hij).mono inter_subset_left inter_subset_left, ?_⟩
  rw [hun] at hs
  unfold restricted
  rw [← iUnion_inter, inter_eq_self_of_subset_right hs]

theorem rates_nonneg (d : ℕ) (ht : 0 < t) (ht' : t < 1 / 32) :
    0 ≤ psi d t ∧ 0 ≤ chordRate d t := by
  have hl : 0 ≤ Real.log (Real.exp 1 / t) := Real.log_nonneg ((one_le_div ht).mpr
    ((by linarith : t ≤ 1).trans (Real.one_le_exp_iff.mpr zero_le_one)))
  unfold psi chordRate
  split <;> constructor <;> positivity

theorem charge_nonneg (F : Set (X d)) (P : Fin m → Set (X d)) (e : Fin m → X d)
    (ht : 0 < t) (ht' : t < 1 / 32) : 0 ≤ charge t F P e := by
  obtain ⟨h1, h2⟩ := rates_nonneg d ht ht'
  apply le_min
  · apply mul_nonneg h1
    apply Real.sSup_nonneg
    rintro _ ⟨u, _, rfl⟩
    exact div_nonneg (sq_nonneg _) (integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  · exact mul_nonneg h2 (Finset.sum_nonneg fun _ _ =>
      integral_nonneg fun _ => ENNReal.toReal_nonneg)

end Packing.Filler
