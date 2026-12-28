-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Packing.Lines

@[expose] public noncomputable section
open MeasureTheory Bornology Filter Set Topology
open scoped Function
namespace Packing

namespace Lines
variable {d : ℕ} {U : Set (X d)} {e x : X d} {t : ℝ}

theorem endpoints_along (ho : IsOpen U) (hb : IsBounded U) (he : ‖e‖ = 1)
    (ht : t ∈ fiber U e x) :
    left U e (x+t • e) = left U e x - t ∧ right U e (x+t • e) = right U e x - t := by
  have ha : fiber U e (x+t • e) = Ioo (left U e x - t) (right U e x - t) := by
    rw [along ht, fiber_eq ho hb he]
    ext r
    constructor
    · rintro ⟨u,⟨hu,hv⟩,rfl⟩
      exact ⟨sub_lt_sub_right hu t,sub_lt_sub_right hv t⟩
    · rintro ⟨h₁,h₂⟩
      exact ⟨r+t,⟨by linarith, by linarith⟩,add_sub_cancel_right r t⟩
  have h := endpoints ho hb he (base ht)
  have hlt := sub_lt_sub_right (h.1.trans h.2) t
  change sInf (fiber U e (x+t • e)) = _ ∧ sSup (fiber U e (x+t • e)) = _
  rw [ha, csInf_Ioo hlt,csSup_Ioo hlt]
  exact ⟨rfl,rfl⟩

theorem length_along (ho : IsOpen U) (hb : IsBounded U) (he : ‖e‖ = 1)
    (ht : t ∈ fiber U e x) : chordLength U e (x+t • e) = chordLength U e x := by
  obtain ⟨h₁,h₂⟩ := endpoints_along ho hb he ht
  rw [length_eq ho hb he (mem ht), h₁,h₂,sub_sub_sub_cancel_right,length_eq ho hb he (base ht)]

theorem reverse (ht : t ∈ fiber U e x) : -t ∈ fiber U e (x+t • e) := by
  rw [along ht]
  exact ⟨0,zero e (base ht),zero_sub _⟩

theorem end_not_mem (ho : IsOpen U) (hb : IsBounded U) (he : ‖e‖ = 1) (hx : x ∈ U) :
    x + right U e x • e ∉ U := by
  intro h
  have h0 := endpoints ho hb he hx
  have hs : Icc 0 (right U e x) ⊆ {t : ℝ | x + t • e ∈ U} := by
    rintro t ⟨hl,ht⟩
    rcases ht.eq_or_lt with rfl|ht'
    · exact h
    exact mem (show t ∈ fiber U e x by rw [fiber_eq ho hb he]; exact ⟨h0.1.trans_le hl,ht'⟩)
  have ht : right U e x ∈ fiber U e x :=
    isPreconnected_Icc.subset_connectedComponentIn (left_mem_Icc.mpr h0.2.le) hs
      (right_mem_Icc.mpr h0.2.le)
  rw [fiber_eq ho hb he] at ht
  exact (lt_irrefl _) ht.2

theorem persist (ho : IsOpen U) (ht : t ∈ fiber U e x) :
    ∀ᶠ y in 𝓝 x, t ∈ fiber U e y := by
  let g : X d × ℝ → X d := fun p => p.1 + p.2 • e
  have hg : Continuous g := by unfold g; fun_prop
  have hs : ({x} : Set (X d)) ×ˢ uIcc 0 t ⊆ g ⁻¹' U := by
    rintro ⟨y,s⟩ ⟨(hy : y = x),hs⟩
    subst y
    have hpre : IsPreconnected (fiber U e x) := isPreconnected_connectedComponentIn
    exact mem (hpre.ordConnected.uIcc_subset (zero e (base ht)) ht hs)
  obtain ⟨V,J,hV,_,hx,hJ,hVJ⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_uIcc (ho.preimage hg) hs
  filter_upwards [hV.mem_nhds (singleton_subset_iff.mp hx)] with y hy
  exact isPreconnected_uIcc.subset_connectedComponentIn left_mem_uIcc
    (show uIcc 0 t ⊆ {s : ℝ | y+s • e ∈ U} from fun s hs => hVJ (mk_mem_prod hy (hJ hs)))
    right_mem_uIcc

theorem length_pos (ho : IsOpen U) (hb : IsBounded U) (he : ‖e‖ = 1) (hx : x ∈ U) :
    0 < chordLength U e x := by
  have hp := endpoints ho hb he hx
  rw [length_eq ho hb he hx]
  exact sub_pos.mpr (hp.1.trans hp.2)

theorem right_nonneg (ho : IsOpen U) (hb : IsBounded U) (he : ‖e‖ = 1) (x : X d) :
    0 ≤ right U e x := by
  by_cases hx : x ∈ U
  · exact (endpoints ho hb he hx).2.le
  · simp [right, empty hx]

theorem right_meas (ho : IsOpen U) (hb : IsBounded U) (he : ‖e‖ = 1) :
    Measurable (right U e) := by
  suffices LowerSemicontinuous (right U e) from this.measurable
  intro x t ht
  by_cases hx : x ∈ U
  · obtain ⟨s,hs,hst⟩ := exists_lt_of_lt_csSup (show (fiber U e x).Nonempty from ⟨0,zero e hx⟩) ht
    filter_upwards [persist ho hs] with y hy
    exact hst.trans_le (le_csSup (fiber_above hb he y) hy)
  · simp [right, empty hx] at ht
    exact Eventually.of_forall fun y => ht.trans_le (right_nonneg ho hb he y)

theorem left_meas (ho : IsOpen U) (hb : IsBounded U) (he : ‖e‖ = 1) :
    Measurable (left U e) := by
  have h : left U e = fun x => right U e x - chordLength U e x := by
    funext x
    by_cases hx : x ∈ U
    · rw [length_eq ho hb he hx]; ring
    · simp [left,right, empty hx,chordLength_eq_zero_of_notMem hx e]
  rw [h]
  exact (right_meas ho hb he).sub (measurable_chordLength ho hb he)

theorem fiber_graph (ho : IsOpen U) (hb : IsBounded U) (he : ‖e‖ = 1) :
    MeasurableSet {p : X d × ℝ | p.2 ∈ fiber U e p.1} := by
  simp only [fiber_eq ho hb he, mem_Ioo, ofPred_and]
  exact (measurableSet_lt ((left_meas ho hb he).comp measurable_fst) measurable_snd).inter
    (measurableSet_lt measurable_snd ((right_meas ho hb he).comp measurable_fst))

end Lines
end Packing
