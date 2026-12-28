-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Deduce the support count from the collar and smoothing data in the width-dependent partition.
module
public import Packing.Core
public import Packing.Filler.Support

@[expose] public noncomputable section
open MeasureTheory Set
namespace Packing.Filler

open Metric

variable {d n : ℕ} {F S : Set (X d)} {D : Count d} {A b : ℝ}
  {Z : Fin n → Cell d}

def transition (S : Set (X d)) (g : X d → ℝ) (x : X d) :=
  |g x - S.indicator (fun _ => (1 : ℝ)) x|

/-- The width-b localization data from §3.6. H is a thickened collar.
The sides of the original cubes are at least b, so a further enlargement by
b/4 still has bounded overlap. Neither the grid count nor an estimate on
the number of boxes covering the support is an input here. -/
structure Localization (D : Count d) (F S : Set (X d)) (Z : Fin n → Cell d) (A b : ℝ)
    (H : Set (X d)) (g : X d → ℝ) : Prop where
  localData : ∀ i, (Z i).Local A b
  inside : ∀ i, (Z i).U ⊆ F
  enlarged : Multiplicity (fun i => thickening (b / 4) (Z i).Q) A
  total : (∑ i, vol (Z i).Q) ≤ A * vol S
  collars : (∑ i, vol (S ∩ (Z i).Q)) ≤ vol S + A * b * loss S
  fill : (∑ i, |vol ((Z i).Q \ S) - vol (Z i).G|) + (∑ i, loss (Z i).G) ≤ A * b * loss S
  keep : N F 1 ≤ (∑ i, D (Z i).U 1 (Z i).W) + A * b * loss S
  cost : (∑ i, (Z i).mass) ≤ A * loss S / b
  thin : volume H ≠ ⊤
  collarSize : vol H ≤ A * b * loss S
  smooth : Continuous g
  compact : HasCompactSupport g
  lip : ∀ x y, |g x - g y| * b ≤ A * dist x y
  integrable : Integrable (transition S g)
  approx : (∫ x, transition S g x) ≤ A * b * loss S
  support : ∀ i, ∀ᵐ x ∂volume.restrict (Z i).U, (Z i).W x ≠ 0 →
    ball x (b / 4) ⊆ H ∨ g x ∈ Icc (1 / 3) (2 / 3)

def Section3IMS (d : ℕ) (D : Count d) (A : ℝ) : Prop :=
  1 ≤ A ∧ ∀ {F S : Set (X d)}, IsOpen F → IsOpen S → Bornology.IsBounded S →
    F ⊆ S → 0 < vol S → ∀ b : ℝ, 1 ≤ b →
    ∃ n : ℕ, ∃ Z : Fin n → Cell d, ∃ H g, Localization D F S Z A b H g

variable {H : Set (X d)} {g : X d → ℝ}

theorem Localization.region (h : Localization D F S Z A b H g) :
    volume (g ⁻¹' Icc (1 / 4) (3 / 4)) ≠ ⊤ ∧
    vol (g ⁻¹' Icc (1 / 4) (3 / 4)) ≤ 4 * A * b * loss S := by
  let R := g ⁻¹' Icc (1 / 4) (3 / 4)
  have hm : MeasurableSet R := measurableSet_Icc.preimage h.smooth.measurable
  have hf : volume R ≠ ⊤ := by
    refine measure_ne_top_of_subset (show R ⊆ tsupport g from ?_) (h.compact.measure_lt_top (μ := volume)).ne
    intro x hx
    apply subset_tsupport g
    change g x ≠ 0
    have : 1 / 4 ≤ g x := hx.1
    linarith
  have hlo : ∀ x ∈ R, (1 : ℝ) / 4 ≤ transition S g x := by
    intro x hx
    have hn : g x ∈ Icc (1 / 4) (3 / 4) := hx
    unfold transition
    by_cases hs : x ∈ S
    · rw [indicator_of_mem hs]
      linarith [hn.2, neg_le_abs (g x - 1)]
    · rw [indicator_of_notMem hs, sub_zero]
      exact hn.1.trans (le_abs_self _)
  have hi := (setIntegral_mono_on (integrableOn_const hf) h.integrable.integrableOn hm hlo).trans
    ((setIntegral_le_integral h.integrable (Filter.Eventually.of_forall fun _ => abs_nonneg _)).trans h.approx)
  rw [setIntegral_const, smul_eq_mul] at hi
  refine ⟨hf, ?_⟩
  change volume.real R ≤ _
  linarith

def radiusFactor (A : ℝ) := 1 / (12 * A)

theorem radiusFactor_mem (ha : 1 ≤ A) :
    0 < radiusFactor A ∧ radiusFactor A ≤ 1 / 4 := by
  have hp : 0 < A := by linarith
  unfold radiusFactor
  refine ⟨by positivity, ?_⟩
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

theorem Localization.near (h : Localization D F S Z A b H g) (ha : 1 ≤ A) (hb : 0 < b) (i) :
    ∀ᵐ x ∂volume.restrict (Z i).U, (Z i).W x ≠ 0 →
      ball x (b * radiusFactor A) ⊆
        (H ∪ g ⁻¹' Icc (1 / 4) (3 / 4)) ∩ thickening (b / 4) (Z i).Q := by
  filter_upwards [h.support i, ae_restrict_mem (h.localData i).op.measurableSet] with x hx hx'
  intro hne y hy
  have hdist : dist y x < b * radiusFactor A := hy
  have hr : dist y x < b / 4 := hdist.trans_le
    ((mul_le_mul_of_nonneg_left (radiusFactor_mem ha).2 hb.le).trans_eq (by ring))
  refine ⟨?_, mem_thickening_iff.mpr ⟨x, (h.localData i).inner hx', hr⟩⟩
  rcases hx hne with hH | ht
  · exact Or.inl (hH hr)
  have ha' : 0 < A := by linarith
  have hdiff : |g y - g x| ≤ 1 / 12 := by
    apply le_of_mul_le_mul_right _ hb
    refine (h.lip y x).trans ((mul_le_mul_of_nonneg_left hdist.le ha'.le).trans_eq ?_)
    unfold radiusFactor
    field_simp
  right
  have hh := abs_le.mp hdiff
  exact ⟨by linarith [ht.1, hh.1], by linarith [ht.2, hh.2]⟩

def coverCost (d : ℕ) (A : ℝ) := max A (5 * A ^ 2 / ballCost d (radiusFactor A))

theorem Localization.toCover (h : Localization D F S Z A b H g) (ha : 1 ≤ A) (hb : 1 ≤ b) :
    ∃ Z' : Fin n → Cell d, Cover D F S Z' (coverCost d A) b := by
  let V := fun i => thickening (b / 4) (Z i).Q
  let T := H ∪ g ⁻¹' Icc (1 / 4) (3 / 4)
  have hT : volume T ≠ ⊤ := measure_union_ne_top h.thin h.region.1
  have hsize : vol T ≤ 5 * A * b * loss S := by
    have hh : vol T ≤ vol H + vol (g ⁻¹' Icc (1 / 4) (3 / 4)) :=
      measureReal_union_le _ _
    linarith [h.collarSize, h.region.2]
  have ha' : 0 < A := by linarith
  have hb' : 0 < b := by linarith
  obtain ⟨hδ, hδ'⟩ := radiusFactor_mem ha
  have hpos := ballCost_pos d hδ
  have hv (i) : volume (T ∩ V i) ≠ ⊤ := measure_ne_top_of_subset inter_subset_left hT
  choose k hk hcenters using fun i => support_packing (hv i) hb' hδ hδ'
  choose c hc using hcenters
  have hl := loss_nonneg S
  have hle : A ≤ coverCost d A := le_max_left _ _
  have hcst : A * b * loss S ≤ coverCost d A * b * loss S := by gcongr
  let Z' := fun i => {Z i with boxes := k i}
  refine ⟨Z', ?_, h.inside, ?_, h.total.trans ?_, h.collars.trans ?_, h.fill.trans hcst,
    h.keep.trans ?_, h.cost.trans ?_, ?_⟩
  · intro i
    have h0 := h.localData i
    refine ⟨⟨h0.cube, h0.bounded, h0.op, h0.outer, h0.inner, h0.sub, h0.disjoint, h0.measurable,
      ?_⟩, c i, ?_⟩
    · filter_upwards [h0.potential] with x hx
      exact ⟨hx.1, hx.2.trans (div_le_div_of_nonneg_right hle (sq_nonneg _))⟩
    · filter_upwards [h.near ha hb' i] with x hx
      exact fun hne => hc i x (hx hne)
  · intro x
    refine le_trans ?_ ((h.enlarged x).trans hle)
    apply Finset.sum_le_sum
    intro i _
    by_cases hx : x ∈ (Z i).U
    · have hy : x ∈ V i := mem_thickening_iff.mpr ⟨x, (h.localData i).inner hx,
        by rw [dist_self]; positivity⟩
      exact (indicator_of_mem hx _).le.trans (indicator_of_mem hy (fun _ => (1 : ℝ))).symm.le
    · rw [indicator_of_notMem (show x ∉ (Z' i).U from hx)]
      exact indicator_nonneg (fun _ _ => zero_le_one) _
  · exact mul_le_mul_of_nonneg_right hle ENNReal.toReal_nonneg
  · exact add_le_add le_rfl hcst
  · exact add_le_add le_rfl hcst
  · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hle hl) hb'.le
  · have hsum := (Finset.sum_le_sum (s := Finset.univ) fun i _ => hk i).trans
      ((volume_overlap (fun i => (show IsOpen (V i) from isOpen_thickening).measurableSet)
        h.enlarged hT).trans (mul_le_mul_of_nonneg_left hsize ha'.le))
    rw [← Finset.mul_sum] at hsum
    have hfac := (div_le_iff₀ hpos).mp (show 5 * A ^ 2 / ballCost d (radiusFactor A) ≤
      coverCost d A from le_max_right _ _)
    change b ^ d * (∑ i, (k i : ℝ)) ≤ _
    apply le_of_mul_le_mul_right _ hpos
    linarith only [hsum, mul_le_mul_of_nonneg_right hfac (mul_nonneg hb'.le hl)]

theorem section3_cover {D : Count d} (h : Section3IMS d D A) :
    Section3Cover d D (coverCost d A) := by
  refine ⟨h.1.trans (le_max_left _ _), ?_⟩
  intro F S ho hs hb hfs hv b hb'
  obtain ⟨n, Z, H, g, hZ⟩ := h.2 ho hs hb hfs hv b hb'
  exact ⟨n, hZ.toCover h.1 hb'⟩

end Packing.Filler
