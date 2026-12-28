-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Measurability, monotonicity and the bounded overlap estimate for chord integrals.
module
public import Packing.Core
public import Packing.Filler.Cover

@[expose] public noncomputable section
open MeasureTheory Set
namespace Packing.Filler

variable {d n m : ℕ} {F G : Set (X d)} {e : X d} {U : Fin n → Set (X d)} {A : ℝ}

private theorem component_iff {s : Set ℝ} {r : ℝ} :
    r ∈ connectedComponentIn s 0 ↔ ∀ a ∈ Icc (0 : ℝ) 1, a * r ∈ s := by
  have h : r ∈ connectedComponentIn s 0 ↔ uIcc 0 r ⊆ s := by
    constructor
    · intro hr
      have h0 := mem_connectedComponentIn (connectedComponentIn_nonempty_iff.mp ⟨r, hr⟩)
      exact (isPreconnected_connectedComponentIn.ordConnected.uIcc_subset h0 hr).trans
        (connectedComponentIn_subset _ _)
    · intro hs
      exact isPreconnected_uIcc.subset_connectedComponentIn left_mem_uIcc hs right_mem_uIcc
  rw [h, ← segment_eq_uIcc, segment_eq_image, image_subset_iff]
  simp [subset_def]

/-- Measurability including points outside the open piece, via the open set
of segments contained in the piece. -/
theorem chordLength_measurable (ho : IsOpen F) (e : X d) :
    Measurable (chordLength F e) := by
  let f : (X d × ℝ) × ℝ → X d := fun p => p.1.1 + (p.2 * p.1.2) • e
  have hf : Continuous f := by unfold f; fun_prop
  let T : Set (X d × ℝ) := {p | ∀ a ∈ Icc (0 : ℝ) 1, f (p, a) ∈ F}
  have hT : IsOpen T := by
    apply isOpen_iff_mem_nhds.mpr
    intro p hp
    have hh : ({p} : Set (X d × ℝ)) ×ˢ Icc (0 : ℝ) 1 ⊆ f ⁻¹' F := by
      rintro ⟨q, a⟩ ⟨hq, ha⟩
      change q = p at hq
      subst q
      exact hp a ha
    obtain ⟨u, v, hu, _, hup, hva, huv⟩ := generalized_tube_lemma isCompact_singleton
      isCompact_Icc (ho.preimage hf) hh
    exact Filter.mem_of_superset (hu.mem_nhds (hup (mem_singleton _)))
      (fun q hq a ha => huv (show (q, a) ∈ u ×ˢ v from ⟨hq, hva ha⟩))
  have heq (x : X d) :
      connectedComponentIn {s : ℝ | x + s • e ∈ F} 0 = Prod.mk x ⁻¹' T := by
    ext r
    exact component_iff
  unfold chordLength
  simp_rw [heq]
  exact (measurable_measure_prodMk_left (ν := volume) hT.measurableSet).ennreal_toReal

private theorem segment_bound (hb : Bornology.IsBounded F) (he : ‖e‖ = 1) {x : X d}
    (hx : x ∈ F) : connectedComponentIn {s : ℝ | x + s • e ∈ F} 0 ⊆
      Icc (-Metric.diam F) (Metric.diam F) := by
  intro s hs
  have h := Metric.dist_le_diam_of_mem hb
    (show x + s • e ∈ F from connectedComponentIn_subset {r : ℝ | x + r • e ∈ F} 0 hs) hx
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, he, mul_one, Real.norm_eq_abs] at h
  exact abs_le.mp h

theorem chordLength_integrable (ho : IsOpen F) (hb : Bornology.IsBounded F) (he : ‖e‖ = 1) :
    IntegrableOn (chordLength F e) F := by
  let I := Icc (-Metric.diam F) (Metric.diam F)
  have hI : volume I ≠ ⊤ := isCompact_Icc.measure_lt_top.ne
  refine (integrableOn_const (C := volume.real I) hb.measure_lt_top.ne).mono'
    (chordLength_measurable ho e).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ chordLength F e x from ENNReal.toReal_nonneg)]
  exact measureReal_mono (μ := volume) (segment_bound hb he hx) hI

theorem chordLength_le (h : G ⊆ F) (hb : Bornology.IsBounded F) (he : ‖e‖ = 1)
    {x : X d} (hx : x ∈ F) : chordLength G e x ≤ chordLength F e x := by
  have hh : {r : ℝ | x + r • e ∈ G} ⊆ {r : ℝ | x + r • e ∈ F} := fun _ hs => h hs
  refine measureReal_mono (μ := volume) (connectedComponentIn_mono 0 hh) ?_
  exact measure_ne_top_of_subset (segment_bound hb he hx) isCompact_Icc.measure_lt_top.ne

theorem sum_chord (ho : IsOpen F) (hb : Bornology.IsBounded F) (he : ‖e‖ = 1)
    (hu : ∀ i, IsOpen (U i)) (hm : Multiplicity U A) :
    (∑ i, chord (F ∩ U i) e) ≤ A * chord F e := by
  let f := F.indicator (chordLength F e)
  let g := fun i => (F ∩ U i).indicator (chordLength (F ∩ U i) e)
  have hf : Integrable f := (chordLength_integrable ho hb he).integrable_indicator ho.measurableSet
  have hg (i : Fin n) : Integrable (g i) :=
    (chordLength_integrable (ho.inter (hu i)) (hb.subset inter_subset_left) he
      ).integrable_indicator (ho.inter (hu i)).measurableSet
  have hff : chord F e = ∫ x, f x := (integral_indicator ho.measurableSet).symm
  have hgg (i : Fin n) : chord (F ∩ U i) e = ∫ x, g i x :=
    (integral_indicator (ho.inter (hu i)).measurableSet).symm
  simp_rw [hff, hgg]
  rw [← integral_finsetSum _ (fun i _ => hg i), ← integral_const_mul]
  apply integral_mono (integrable_finsetSum _ (fun i _ => hg i)) (hf.const_mul _)
  intro x
  have hn : 0 ≤ f x := indicator_nonneg (fun _ _ => ENNReal.toReal_nonneg) _
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hm x) hn)
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  by_cases hx : x ∈ F ∩ U i
  · simp only [f, g, indicator_of_mem hx, indicator_of_mem hx.1, indicator_of_mem hx.2, one_mul]
    exact chordLength_le inter_subset_left hb he hx.1
  · simp only [g, indicator_of_notMem hx]
    exact mul_nonneg (indicator_nonneg (fun _ _ => zero_le_one) _) hn

theorem sum_chords {P : Fin m → Set (X d)} {v : Fin m → X d} (hp : pieces F P v)
    (hu : ∀ i, IsOpen (U i)) (hm : Multiplicity U A) :
    (∑ i, chords (restricted P (U i)) v) ≤ A * chords P v := by
  unfold chords restricted
  rw [Finset.sum_comm, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => sum_chord (hp.1 j).1 (hp.1 j).2.1 (hp.1 j).2.2 hu hm

end Packing.Filler
