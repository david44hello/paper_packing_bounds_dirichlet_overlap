-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Control layers of a convex section by packing translates along a chord.
module
public import Packing.Core
public import Packing.Boxes.Motion
public import Packing.Boxes.Phase

@[expose] public noncomputable section
open MeasureTheory Set Bornology Filter
open scoped Pointwise ENNReal Topology
namespace Packing.Boxes
variable {m : ℕ} {U : Set (X (m+1))} {v b k : ℝ}

open Metric
open scoped symmDiff
variable {D : Sides m b} {S E : Set (X m)} {r : ℝ} {z : X m}

lemma shift_vol (S : Set (X m)) (z : X m) : vol (shift S z) = vol S := by
  change (volume ((· + (-z)) ⁻¹' S)).toReal = _
  rw [measure_preimage_add_right]
  rfl

lemma shift_meas (h : MeasurableSet S) (z : X m) : MeasurableSet (shift S z) :=
  h.preimage (continuous_id.sub continuous_const).measurable

lemma pack_le {ι : Type} (I : Finset ι) (f : ι → Set (X m))
    (hdis : (I : Set ι).PairwiseDisjoint f)
    (hm : ∀ i ∈ I, MeasurableSet (f i)) (hb : ∀ i ∈ I, IsBounded (f i))
    {a : ℝ} (ha : ∀ i ∈ I, a ≤ vol (f i)) :
    (I.card:ℝ)*a ≤ vol (⋃ i ∈ I, f i) := by
  change _ ≤ volume.real _
  rw [measureReal_biUnion_finset hdis hm (fun i hi => (hb i hi).measure_lt_top.ne)]
  simpa [vol, Measure.real] using Finset.sum_le_sum ha

lemma vol_mono {S E : Set (X m)} (hs : S ⊆ E) (he : IsBounded E) :
    vol S ≤ vol E := measureReal_mono hs he.measure_lt_top.ne

lemma Fits.enlarge (h : Fits D S) (he : ∀ x ∈ E, ∃ y ∈ S, ‖x-y‖ ≤ b) :
    Fits (D.scale (show (0:ℝ) < 3 by norm_num)) E := by
  obtain ⟨t,ht⟩ := h
  refine ⟨fun i => t i - D.side i, ?_⟩
  intro x hx i
  obtain ⟨y,hy,hd⟩ := he x hx
  have hi := (PiLp.norm_apply_le (x-y) i).trans (hd.trans (D.le i))
  change ‖x i - y i‖ ≤ _ at hi
  rw [Real.norm_eq_abs, abs_le] at hi
  change x i ∈ Icc (t i-D.side i) (t i-D.side i+3*D.side i)
  constructor <;> linarith [(ht y hy i).1, (ht y hy i).2]

lemma Fits.thick (h : Fits D S) (hr : r ≤ b) :
    Fits (D.scale (show (0:ℝ) < 3 by norm_num)) (thickening r S) := by
  apply h.enlarge
  intro x hx
  obtain ⟨y,hy,hd⟩ := mem_thickening_iff.mp hx
  exact ⟨y,hy, by rw [← dist_eq_norm]; exact hd.le.trans hr⟩

def exits (S : Set (X m)) (z : X m) := {x ∈ S | x+z ∉ S}

lemma exits_meas (hm : MeasurableSet S) (z : X m) : MeasurableSet (exits S z) :=
  hm.diff (hm.preimage (continuous_id.add continuous_const).measurable)

lemma exits_bd (hb : IsBounded S) (z : X m) : IsBounded (exits S z) :=
  hb.subset (fun _ hx => hx.1)

lemma beyond (hc : Convex ℝ S) {x : X m} (hx : x ∈ exits S z) {t : ℝ} (ht : 1 ≤ t) :
    x + t • z ∉ S := by
  intro hh
  have ht' : 0 < t := by linarith
  have h := hc.add_smul_sub_mem hx.1 hh
    (show t⁻¹ ∈ Icc (0:ℝ) 1 from ⟨by positivity,inv_le_one_of_one_le₀ ht⟩)
  rw [add_sub_cancel_left,inv_smul_smul₀ ht'.ne'] at h
  exact hx.2 h

lemma translates_disjoint (hc : Convex ℝ S) {i j : ℕ} (hij : i < j) :
    Disjoint (shift (exits S z) ((i:ℝ) • z)) (shift (exits S z) ((j:ℝ) • z)) := by
  refine disjoint_left.mpr fun x hx hy => ?_
  have ht : (1 : ℝ) ≤ (j:ℝ) - i := by
    have : (i:ℝ)+1 ≤ j := by exact_mod_cast hij
    linarith
  have h := beyond hc (show x-(j:ℝ) • z ∈ exits S z from hy) ht
  rw [sub_smul, ← add_sub_assoc, sub_add_cancel] at h
  exact h hx.1

/-- Each line parallel to z contributes only its final step. No perimeter formula. -/
lemma exits_bound (hs : Usable S) (hf : Fits D S) (hr : 0 < r) (hz : ‖z‖ ≤ r) :
    vol (exits S z) ≤ 3^m * r * D.H := by
  let n := ⌊b/r⌋₊ + 1
  let f := fun i : ℕ => shift (exits S z) ((i:ℝ) • z)
  have hbd := exits_bd hs.2.1 z
  have he : Fits (D.scale (show (0:ℝ) < 3 by norm_num)) (⋃ i ∈ Finset.range n, f i) := by
    apply hf.enlarge
    intro x hx
    obtain ⟨i,hi,hx⟩ := mem_iUnion₂.mp hx
    refine ⟨x - (i:ℝ) • z, hx.1, ?_⟩
    rw [sub_sub_cancel, norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _)]
    have hi' : (i:ℝ) ≤ b/r := (Nat.cast_le.mpr
      (Nat.le_of_lt_succ (Finset.mem_range.mp hi))).trans
        (Nat.floor_le (div_nonneg D.pos.le hr.le))
    exact (mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg i)).trans ((le_div_iff₀ hr).mp hi')
  have hd : (Finset.range n : Set ℕ).PairwiseDisjoint f := by
    intro i _ j _ hij
    rcases hij.lt_or_gt with h|h
    · exact translates_disjoint hs.2.2 h
    · exact (translates_disjoint hs.2.2 h).symm
  have hh := (pack_le (Finset.range n) f hd (fun i _ =>
    shift_meas (exits_meas hs.1.measurableSet z) _) (fun i _ => shift_bd hbd _)
    (a := vol (exits S z)) (fun i _ => (shift_vol _ _).ge)).trans he.vol_le
  rw [Finset.card_range, Sides.size_scale] at hh
  have hn : b/r ≤ (n:ℝ) := by simpa [n] using (Nat.lt_floor_add_one (b/r)).le
  have h' := (mul_le_mul_of_nonneg_right hn
    (show 0 ≤ vol (exits S z) from ENNReal.toReal_nonneg)).trans hh
  rw [div_mul_eq_mul_div, div_le_iff₀ hr] at h'
  rw [Sides.H, ← mul_div_assoc, le_div_iff₀ D.pos]
  linarith only [h']

lemma shift_diff_le (hs : Usable S) (hf : Fits D S) (hz : ‖z‖ ≤ 1) :
    vol (S ∆ shift S z) ≤ 2 * 3^m * D.H := by
  have he : S ∆ shift S z = exits S (-z) ∪ shift (exits S z) z := by
    ext x
    simp [mem_symmDiff, shift, exits, sub_eq_add_neg, and_comm]
  rw [he]
  apply (measureReal_union_le _ _).trans
  change vol (exits S (-z)) + vol (shift (exits S z) z) ≤ _
  rw [shift_vol]
  linarith [exits_bound hs hf one_pos hz, exits_bound hs hf one_pos (z := -z) (by simpa)]

lemma transverse {A : Frame m} (h : Layout U v A D) (z : X m) (hz : ‖z‖ ≤ 1) :
    vol (U ∆ shift U (coord A (0,z))) ≤ (2*3^m)*axial A U*D.H := by
  let Z := coord A (0,z)
  have hm := h.op.measurableSet
  have hi := slice_integral (hm.symmDiff (shift_meas hm Z))
    ((h.bd.union (shift_bd h.bd Z)).subset symmDiff_subset_union) A
  let e := 2*3^m*D.H
  have hp := (heights_open h.op A).measurableSet
  have hh : Integrable ((heights A U).indicator (fun _ => e)) :=
    (integrable_indicator_iff hp).mpr (integrableOn_const (heights_bd h.bd A).measure_lt_top.ne)
  rw [← hi.2]
  apply le_trans (b := ∫ x, (heights A U).indicator (fun _ => e) x)
  · apply integral_mono_ae hi.1 hh
    filter_upwards [h.sections] with x hx
    have he : slice A (U ∆ shift U Z) x = slice A U x ∆ shift (slice A U x) z := by
      ext y
      simp [slice,shift,mem_symmDiff,Z,← map_sub]
    rw [he]
    by_cases hn : x ∈ heights A U
    · rw [indicator_of_mem hn]
      exact shift_diff_le ⟨slice_open h.op A x,slice_bd h.bd A x,hx.1⟩ hx.2 hz
    · rw [indicator_of_notMem hn, not_nonempty_iff_eq_empty.mp hn]
      simp [shift,vol]
  · rw [integral_indicator_const e hp,smul_eq_mul,axial]
    unfold e
    exact le_of_eq (by ring)

end Packing.Boxes
