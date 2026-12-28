-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Packing.Core

@[expose] public noncomputable section
namespace Packing


open MeasureTheory Set Filter Topology

variable {d : ℕ} {U V : Set (X d)} {e : X d}

theorem chordLength_nonneg (U : Set (X d)) (e x : X d) :
    0 ≤ chordLength U e x :=
  ENNReal.toReal_nonneg

theorem chordLength_eq_zero_of_notMem {x : X d} (hx : x ∉ U) (e : X d) :
    chordLength U e x = 0 := by
  have h0 : (0 : ℝ) ∉ {s : ℝ | x + s • e ∈ U} := by
    simp [hx]
  rw [chordLength, connectedComponentIn_eq_empty h0, measure_empty,
    ENNReal.toReal_zero]

private theorem chordComponent_volume_le (hb : Bornology.IsBounded U)
    (he : ‖e‖ = 1) (x : X d) :
    volume (connectedComponentIn {s : ℝ | x + s • e ∈ U} 0) ≤
      ENNReal.ofReal (Metric.diam U) := by
  refine (Real.volume_le_diam _).trans
    (Metric.ediam_le_of_forall_dist_le ?_)
  intro a ha b hb'
  have hsub := connectedComponentIn_subset {s : ℝ | x + s • e ∈ U} 0
  have haU : x + a • e ∈ U := hsub ha
  have hbU : x + b • e ∈ U := hsub hb'
  have hd := Metric.dist_le_diam_of_mem hb haU hbU
  simpa only [dist_eq_norm_sub, add_sub_add_left_eq_sub, ← sub_smul,
    norm_smul, he, mul_one] using hd

private theorem chordComponent_volume_ne_top (hb : Bornology.IsBounded U)
    (he : ‖e‖ = 1) (x : X d) :
    volume (connectedComponentIn {s : ℝ | x + s • e ∈ U} 0) ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (chordComponent_volume_le hb he x)

theorem chordLength_le_diam (hb : Bornology.IsBounded U)
    (he : ‖e‖ = 1) (x : X d) :
    chordLength U e x ≤ Metric.diam U :=
  ENNReal.toReal_le_of_le_ofReal Metric.diam_nonneg
    (chordComponent_volume_le hb he x)

/-- Inclusion enlarges the component of the line section through each point. -/
theorem chordLength_mono (hUV : U ⊆ V) (hbV : Bornology.IsBounded V)
    (he : ‖e‖ = 1) (x : X d) :
    chordLength U e x ≤ chordLength V e x := by
  have hline : {s : ℝ | x + s • e ∈ U} ⊆ {s : ℝ | x + s • e ∈ V} :=
    fun _ hs => hUV hs
  exact ENNReal.toReal_mono (chordComponent_volume_ne_top hbV he x)
    (measure_mono (connectedComponentIn_mono 0 hline))

/-- Every nonnegative strict lower bound on the component length is
witnessed by a closed interval containing zero and lying in the section. -/
private theorem exists_long_chord_interval {S : Set ℝ} {t : ℝ}
    (ht0 : 0 ≤ t)
    (ht : t < (volume (connectedComponentIn S 0)).toReal) :
    ∃ a b : ℝ, (0 : ℝ) ∈ Icc a b ∧ Icc a b ⊆ S ∧ t < b - a := by
  let C := connectedComponentIn S 0
  have hex : ∃ a ∈ C, ∃ b ∈ C, t < b - a := by
    by_contra! h
    apply ht.not_ge
    refine ENNReal.toReal_le_of_le_ofReal ht0
      ((Real.volume_le_diam C).trans ?_)
    refine Metric.ediam_le_of_forall_dist_le ?_
    intro a ha b hb
    rw [Real.dist_eq, abs_sub_le_iff]
    exact ⟨h b hb a ha, h a ha b hb⟩
  obtain ⟨a, ha, b, hb, hab⟩ := hex
  have hne : (connectedComponentIn S 0).Nonempty := ⟨a, ha⟩
  have h0 : (0 : ℝ) ∈ C :=
    mem_connectedComponentIn (connectedComponentIn_nonempty_iff.mp hne)
  have hc : IsPreconnected C := isPreconnected_connectedComponentIn
  have hlo : min a 0 ∈ C := min_rec' (· ∈ C) ha h0
  have hhi : max b 0 ∈ C := max_rec' (· ∈ C) hb h0
  refine ⟨min a 0, max b 0, ⟨min_le_right _ _, le_max_right _ _⟩, ?_, ?_⟩
  · exact (hc.Icc_subset hlo hhi).trans (connectedComponentIn_subset S 0)
  · exact hab.trans_le (sub_le_sub (le_max_left _ _) (min_le_left _ _))

/-- A compact segment through zero in an open line section persists
in the components of all sufficiently nearby parallel sections. -/
private theorem eventually_chord_interval (hU : IsOpen U)
    {x : X d} {a b : ℝ} (h0 : (0 : ℝ) ∈ Icc a b)
    (hI : Icc a b ⊆ {s : ℝ | x + s • e ∈ U}) :
    ∀ᶠ y in 𝓝 x,
      Icc a b ⊆ connectedComponentIn {s : ℝ | y + s • e ∈ U} 0 := by
  let F : X d × ℝ → X d := fun p => p.1 + p.2 • e
  have hF : Continuous F := by
    unfold F
    fun_prop
  have hsub : ({x} : Set (X d)) ×ˢ Icc a b ⊆ F ⁻¹' U := by
    rintro ⟨y, s⟩ ⟨(rfl : y = x), hs⟩
    exact hI hs
  obtain ⟨W, J, hW, _, hxW, hJ, hWJ⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc
      (hU.preimage hF) hsub
  refine eventually_of_mem (hW.mem_nhds (singleton_subset_iff.mp hxW)) ?_
  intro y hy
  refine isPreconnected_Icc.subset_connectedComponentIn h0 ?_
  intro s hs
  exact hWJ (Set.mk_mem_prod hy (hJ hs))

theorem lowerSemicontinuous_chordLength (hU : IsOpen U)
    (hb : Bornology.IsBounded U) (he : ‖e‖ = 1) :
    LowerSemicontinuous (chordLength U e) := by
  intro x t ht
  rcases lt_or_ge t 0 with hneg | ht0
  · exact Eventually.of_forall fun y =>
      hneg.trans_le (chordLength_nonneg U e y)
  obtain ⟨a, b, h0, hI, hab⟩ :=
    exists_long_chord_interval
      (S := {s : ℝ | x + s • e ∈ U}) ht0 ht
  filter_upwards [eventually_chord_interval hU h0 hI] with y hy
  have hle := ENNReal.toReal_mono
    (chordComponent_volume_ne_top hb he y) (measure_mono hy)
  have hab' : a ≤ b := h0.1.trans h0.2
  rw [Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab')] at hle
  exact hab.trans_le hle

theorem measurable_chordLength (hU : IsOpen U)
    (hb : Bornology.IsBounded U) (he : ‖e‖ = 1) :
    Measurable (chordLength U e) :=
  (lowerSemicontinuous_chordLength hU hb he).measurable

theorem integrableOn_chordLength (hU : IsOpen U)
    (hb : Bornology.IsBounded U) (he : ‖e‖ = 1) :
    IntegrableOn (chordLength U e) U := by
  refine IntegrableOn.of_bound hb.measure_lt_top
    (measurable_chordLength hU hb he).aestronglyMeasurable
    (Metric.diam U) ?_
  refine Eventually.of_forall fun x => ?_
  rw [Real.norm_of_nonneg (chordLength_nonneg U e x)]
  exact chordLength_le_diam hb he x

theorem integrable_chordLength (hU : IsOpen U)
    (hb : Bornology.IsBounded U) (he : ‖e‖ = 1) :
    Integrable (chordLength U e) := by
  apply (integrableOn_chordLength hU hb he).integrable_of_forall_notMem_eq_zero
  intro x hx
  exact chordLength_eq_zero_of_notMem hx e

theorem chord_eq_integral (U : Set (X d)) (e : X d) :
    chord U e = ∫ x, chordLength U e x := by
  unfold chord
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  exact chordLength_eq_zero_of_notMem hx e

/-- The integral of the component length is monotone under inclusion
of bounded open sets in a fixed unit direction. -/
theorem chord_mono (hU : IsOpen U) (hV : IsOpen V)
    (hbV : Bornology.IsBounded V) (hUV : U ⊆ V) (he : ‖e‖ = 1) :
    chord U e ≤ chord V e := by
  rw [chord_eq_integral, chord_eq_integral]
  exact integral_mono
    (integrable_chordLength hU (hbV.subset hUV) he)
    (integrable_chordLength hV hbV he)
    (fun x => chordLength_mono hUV hbV he x)

end Packing
