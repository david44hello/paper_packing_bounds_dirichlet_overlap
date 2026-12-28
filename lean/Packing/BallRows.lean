-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Packing.PeriodicExamples.Planar

@[expose] public section
open MeasureTheory Bornology Set Filter Topology Metric
namespace Packing.Periodic

/-- The strict planar specialization of Theorem 1.1 in the companion paper
on ball sections, version 2. The coordinates are fixed and the domain bounded. -/
def PlanarBallBound : Prop :=
  ∀ B : Set (X 2), IsOpen B → IsBounded B → B.Nonempty →
    (∀ᵐ t, row B t = ∅ ∨ ∃ a r : ℝ, 0 < r ∧ row B t = ball a r) →
    ∀ E : ℝ, 0 < E → N B E < L 2 * vol B * E ^ ((2:ℝ)/2)

private theorem interval_is_ball {S : Set ℝ} (ho : IsOpen S) (hb : IsBounded S)
    (hn : S.Nonempty) (hc : S.OrdConnected) : ∃ a r : ℝ, 0 < r ∧ S = ball a r := by
  have eq : S = Ioo (sInf S) (sSup S) := by
    ext t
    constructor
    · intro ht
      have hm := ho.mem_nhds ht
      have h₁ : ∀ᶠ s in 𝓝[<] t, s < t := self_mem_nhdsWithin
      have h₂ : ∀ᶠ s in 𝓝[>] t, t < s := self_mem_nhdsWithin
      obtain ⟨a,ha,ha'⟩ := (h₁.and (eventually_nhdsWithin_of_eventually_nhds hm)).exists
      obtain ⟨b,hb',hb''⟩ := (h₂.and (eventually_nhdsWithin_of_eventually_nhds hm)).exists
      exact ⟨(csInf_le hb.bddBelow ha').trans_lt ha,
        hb'.trans_le (le_csSup hb.bddAbove hb'')⟩
    · rintro ⟨hl,hr⟩
      obtain ⟨a,ha,hlt⟩ := exists_lt_of_csInf_lt hn hl
      obtain ⟨b,hb',hgt⟩ := exists_lt_of_lt_csSup hn hr
      exact hc.out ha hb' ⟨hlt.le,hgt.le⟩
  have he : sInf S < sSup S := nonempty_Ioo.mp (eq ▸ hn)
  refine ⟨(sInf S+sSup S)/2,(sSup S-sInf S)/2,by linarith,?_⟩
  refine eq.trans ?_
  rw [Real.ball_eq_Ioo]
  congr 1 <;> ring

theorem interval_estimate (ht : PlanarBallBound) : IntervalEstimate := by
  intro B ho hb hn h E he
  refine (ht B ho hb hn ?_ E he).le
  filter_upwards [h] with t hrow
  rcases (row B t).eq_empty_or_nonempty with h0|hne
  · exact Or.inl h0
  refine Or.inr (interval_is_ball ?_ ?_ hne hrow)
  · have hc : Continuous (fun s : ℝ => (WithLp.toLp 2 ![t,s] : X 2)) := by
      refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
        (show Continuous (fun s : ℝ => ![t,s]) from continuous_pi ?_)
      intro i
      fin_cases i <;> simp <;> fun_prop
    exact ho.preimage hc
  · have hcomp := hb.isCompact_closure.image
      (show Continuous (fun x : X 2 => x 1) from by fun_prop)
    exact hcomp.isBounded.subset fun s hs => ⟨_,subset_closure hs,rfl⟩

end Packing.Periodic
