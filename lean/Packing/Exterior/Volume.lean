-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Pay for the transition set and the collars once in a common exceptional region.
module
public import Packing.Core
public import Packing.Exterior.Angles

@[expose] public noncomputable section
open MeasureTheory Set Metric Filter Topology
open scoped ContDiff ENNReal
namespace Packing.Exterior
open Stability
open Filler
variable {d n : ℕ} {S F C Q : Set (X d)} {K b : ℝ} {g : X d → ℝ} {x : X d}

def bad (S : Set (X d)) (g : X d → ℝ) := {x | 1/8 ≤ transition S g x}
def layer (S C Q : Set (X d)) (g : X d → ℝ) := (Q \ C) ∪ (bad S g ∩ Q)

theorem good (hx : x ∉ bad S g) :
    (x ∈ S → 7/8 < g x) ∧ (x ∉ S → g x < 1/8) := by
  have h : |g x - chi S x| < 1/8 := lt_of_not_ge hx
  constructor
  · intro hs
    rw [chi,indicator_of_mem hs] at h
    linarith [(abs_lt.mp h).1]
  · intro hs
    rw [chi,indicator_of_notMem hs, sub_zero] at h
    exact (abs_lt.mp h).2

theorem bad_meas (ho : IsOpen S) (hg : Continuous g) : MeasurableSet (bad S g) :=
  measurableSet_le measurable_const (hg.measurable.sub
    (measurable_const.indicator ho.measurableSet)).abs

theorem bad_bound (hb : Bornology.IsBounded S) (hs : HasCompactSupport g) :
    Bornology.IsBounded (bad S g) := by
  refine (hb.union hs.isBounded).subset ?_
  intro y hy
  by_cases h : y ∈ S
  · exact Or.inl h
  right
  apply subset_tsupport
  change g y ≠ 0
  have h' : 1/8 ≤ |g y - chi S y| := hy
  rw [chi, indicator_of_notMem h, sub_zero] at h'
  exact fun hz => by norm_num [hz] at h'

theorem bad_vol (ho : IsOpen S) (hb : Bornology.IsBounded S) (hp : 1 ≤ b) :
    vol (bad S (smooth S b)) ≤ 32 * b * loss S := by
  have h : 0 < b := by linarith
  obtain ⟨hi,ha⟩ := smooth_L1 ho hb hp
  have hc := (smooth_diff ho hb h).continuous
  have hn := (bad_bound hb (smooth_compact hb h)).measure_lt_top (μ := volume)
  have he := (setIntegral_mono_on (integrableOn_const (C := (1:ℝ)/8) hn.ne)
    hi.integrableOn (bad_meas ho hc) (fun _ hx => hx)).trans
    ((setIntegral_le_integral hi (Eventually.of_forall fun _ => abs_nonneg _)).trans ha)
  rw [setIntegral_const, smul_eq_mul] at he
  change volume.real _ ≤ _
  linarith

theorem layer_meas (ho : IsOpen S) (hc : IsOpen C) (hq : IsOpen Q) (hg : Continuous g) :
    MeasurableSet (layer S C Q g) :=
  (hq.measurableSet.diff hc.measurableSet).union ((bad_meas ho hg).inter hq.measurableSet)

theorem layer_sub (S C Q : Set (X d)) (g : X d → ℝ) : layer S C Q g ⊆ Q :=
  union_subset sdiff_subset inter_subset_right

theorem layer_sum {C Q : Fin n → Set (X d)} (h : Cubes S K b C Q)
    (ho : IsOpen S) (hb : Bornology.IsBounded S) (hp : 1 ≤ b) (hk : 1 ≤ K) :
    (∑ i, vol (layer S (C i) (Q i) (smooth S b))) ≤ 33 * K * b * loss S := by
  let T := bad S (smooth S b)
  have ht : volume T ≠ ⊤ :=
    (bad_bound hb (smooth_compact hb (show 0 < b by linarith))).measure_lt_top.ne
  have hm : Multiplicity Q K := by
    intro x
    refine le_trans (Finset.sum_le_sum fun i _ => ?_) (h.enlarged x)
    by_cases hx : x ∈ Q i
    · rw [indicator_of_mem hx, indicator_of_mem (self_subset_thickening
        (show 0 < b / 4 by linarith) _ hx)]
    · rw [indicator_of_notMem hx]
      exact indicator_nonneg (fun _ _ => zero_le_one) _
  have hsum := (volume_overlap (fun i => (h.op i).measurableSet) hm ht).trans
    (mul_le_mul_of_nonneg_left (bad_vol ho hb hp) (zero_le_one.trans hk))
  refine (Finset.sum_le_sum (fun i _ => show vol (layer S (C i) (Q i) (smooth S b)) ≤
      vol (Q i \ C i) + vol (T ∩ Q i) from measureReal_union_le _ _)).trans ?_
  rw [Finset.sum_add_distrib]
  linarith only [h.collars, hsum]

theorem vol_union_le {A B D : Set (X d)} (ha : Bornology.IsBounded A)
    (hb : Bornology.IsBounded B) (h : D ⊆ A ∪ B) : vol D ≤ vol A + vol B :=
  (measureReal_mono h (ha.union hb).measure_lt_top.ne).trans (measureReal_union_le A B)

theorem outside_vol {C Q : Fin n → Set (X d)} (h : Cubes S K b C Q)
    (ho : IsOpen S) (hb : Bornology.IsBounded S) (hp : 1 ≤ b) (hfs : F ⊆ S) :
    vol (rest F (fun i => outside (C i) (smooth S b)) Finset.univ) ≤
      (K+32) * b * loss S := by
  have hbad := bad_bound hb (smooth_compact hb (show 0 < b by linarith))
  refine (vol_union_le (hb.subset (show S \ ⋃ i, C i ⊆ S from sdiff_subset)) hbad ?_).trans
    ((add_le_add h.omitted (bad_vol ho hb hp)).trans_eq (by ring))
  rintro x ⟨hx,hx'⟩
  by_cases ht : x ∈ bad S (smooth S b)
  · exact Or.inr ht
  refine Or.inl ⟨hfs hx,?_⟩
  rintro hU
  obtain ⟨i,hi⟩ := mem_iUnion.mp hU
  have hz : x ∈ outside (C i) (smooth S b) := mem_iInter₂.mp hx' i (Finset.mem_univ i)
  have hg : smooth S b x < 2/3 := hz.resolve_left (fun hc => hc (subset_closure hi))
  linarith [(good ht).1 (hfs hx)]

theorem vol_filler (hb : Bornology.IsBounded Q) :
    |vol (Q \ S) - vol (filler Q g)| ≤ vol (layer S C Q g) := by
  have ht := hb.subset (layer_sub S C Q g)
  rw [abs_le]
  constructor
  · have hs : filler Q g ⊆ (Q \ S) ∪ layer S C Q g := by
      rintro x ⟨hq,hg⟩
      by_cases h : x ∈ S
      · refine Or.inr (Or.inr ⟨?_,hq⟩)
        by_contra he
        linarith [(good he).1 h, show g x < 1/3 from hg]
      exact Or.inl ⟨hq,h⟩
    linarith only [vol_union_le (hb.subset sdiff_subset) ht hs]
  · have hs : Q \ S ⊆ filler Q g ∪ layer S C Q g := by
      rintro x ⟨hq,h⟩
      by_cases he : x ∈ bad S g
      · exact Or.inr (Or.inr ⟨he,hq⟩)
      exact Or.inl ⟨hq,show g x < 1/3 by linarith [(good he).2 h]⟩
    have hv := vol_union_le (A := filler Q g) (hb.subset inter_subset_left) ht hs
    exact sub_le_iff_le_add'.mpr hv

end Packing.Exterior
