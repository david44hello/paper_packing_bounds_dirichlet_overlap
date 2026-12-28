-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Packing.Chord

@[expose] public noncomputable section
open MeasureTheory Bornology Filter Set Topology
open scoped Function
namespace Packing

namespace Lines
variable {d : ℕ} {U : Set (X d)} {x e : X d} {r t : ℝ}

def fiber (U : Set (X d)) (e x : X d) := connectedComponentIn {t : ℝ | x+t • e ∈ U} 0
def left (U : Set (X d)) (e x : X d) := sInf (fiber U e x)
def right (U : Set (X d)) (e x : X d) := sSup (fiber U e x)

theorem mem (ht : t ∈ fiber U e x) : x + t • e ∈ U :=
  connectedComponentIn_subset {s : ℝ | x+s • e ∈ U} 0 ht

theorem zero (e : X d) (hx : x ∈ U) : 0 ∈ fiber U e x :=
  mem_connectedComponentIn (by simpa using hx)

theorem base (ht : t ∈ fiber U e x) : x ∈ U := by
  have hh := connectedComponentIn_nonempty_iff.mp (show (fiber U e x).Nonempty from ⟨t,ht⟩)
  simpa using hh

theorem empty (hx : x ∉ U) (e : X d) : fiber U e x = ∅ :=
  eq_empty_of_forall_notMem fun _ ht => hx (base ht)

theorem fiber_open (ho : IsOpen U) (e x : X d) : IsOpen (fiber U e x) :=
  (ho.preimage (show Continuous (fun t : ℝ => x + t • e) by fun_prop)).connectedComponentIn

theorem radius_bound (hb : IsBounded U) (he : ‖e‖ = 1) (ht : t ∈ fiber U e x) :
    |t| ≤ Metric.diam U := by
  have h := Metric.dist_le_diam_of_mem hb (mem ht) (base ht)
  simpa [dist_eq_norm, norm_smul,he] using h

theorem fiber_below (hb : IsBounded U) (he : ‖e‖ = 1) (x : X d) : BddBelow (fiber U e x) :=
  ⟨-Metric.diam U,fun _ ht => (abs_le.mp (radius_bound hb he ht)).1⟩

theorem fiber_above (hb : IsBounded U) (he : ‖e‖ = 1) (x : X d) : BddAbove (fiber U e x) :=
  ⟨Metric.diam U,fun _ ht => (abs_le.mp (radius_bound hb he ht)).2⟩

theorem fiber_eq (ho : IsOpen U) (hb : IsBounded U) (he : ‖e‖ = 1) (x : X d) :
    fiber U e x = Ioo (left U e x) (right U e x) := by
  by_cases hx : x ∈ U
  · have hn : (fiber U e x).Nonempty := ⟨0,zero e hx⟩
    ext t
    constructor
    · intro ht
      have hm := (fiber_open ho e x).mem_nhds ht
      have h₁ : ∀ᶠ s in 𝓝[<] t, s < t := self_mem_nhdsWithin
      have h₂ : ∀ᶠ s in 𝓝[>] t, t < s := self_mem_nhdsWithin
      obtain ⟨a,ha,ha'⟩ := (h₁.and (eventually_nhdsWithin_of_eventually_nhds hm)).exists
      obtain ⟨b,hb',hb''⟩ := (h₂.and (eventually_nhdsWithin_of_eventually_nhds hm)).exists
      exact ⟨(csInf_le (fiber_below hb he x) ha').trans_lt ha,
        hb'.trans_le (le_csSup (fiber_above hb he x) hb'')⟩
    · rintro ⟨hl,hr⟩
      obtain ⟨a,ha,hlt⟩ := exists_lt_of_csInf_lt hn hl
      obtain ⟨b,hb',hgt⟩ := exists_lt_of_lt_csSup hn hr
      exact isPreconnected_connectedComponentIn.Icc_subset ha hb' ⟨hlt.le,hgt.le⟩
  · simp [left,right,empty hx]

theorem endpoints (ho : IsOpen U) (hb : IsBounded U) (he : ‖e‖ = 1) (hx : x ∈ U) :
    left U e x < 0 ∧ 0 < right U e x := by
  have h := zero e hx
  rw [fiber_eq ho hb he] at h
  exact h

theorem length_eq (ho : IsOpen U) (hb : IsBounded U) (he : ‖e‖ = 1) (hx : x ∈ U) :
    chordLength U e x = right U e x - left U e x := by
  have hp := endpoints ho hb he hx
  change (volume (fiber U e x)).toReal = _
  rw [fiber_eq ho hb he,Real.volume_Ioo,ENNReal.toReal_ofReal (sub_nonneg.mpr (hp.1.trans hp.2).le)]

theorem along (ht : t ∈ fiber U e x) :
    fiber U e (x+t • e) = (fun r : ℝ => r-t) '' fiber U e x := by
  let A : Set ℝ := {r : ℝ | x + r • e ∈ U}
  let B : Set ℝ := {r : ℝ | x + t • e + r • e ∈ U}
  have hsub : (fun r : ℝ => r-t) '' A = B := by
    ext s
    constructor
    · rintro ⟨r,hr,rfl⟩
      simpa [B,← add_assoc,sub_smul,add_assoc,add_sub_cancel] using
        (show x + r • e ∈ U from hr)
    · intro h
      exact ⟨t+s,by simpa [A,add_smul,← add_assoc] using
        (show x+t • e+s • e ∈ U from h),by ring⟩
  let g := Homeomorph.subRight t
  have heq : connectedComponentIn A t = connectedComponentIn A 0 :=
    (connectedComponentIn_eq ht).symm
  have hm : t ∈ A := mem ht
  have hh := g.image_connectedComponentIn hm
  change _ = connectedComponentIn ((fun r : ℝ => r-t) '' A) (t-t) at hh
  rw [heq,hsub,sub_self] at hh
  exact hh.symm

end Lines
end Packing
