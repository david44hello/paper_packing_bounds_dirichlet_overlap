-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Packing.Geometry.Tree

@[expose] public noncomputable section
open MeasureTheory Bornology Filter Set Topology
open scoped Function
namespace Packing

namespace Geometry.Block
variable {d : ℕ} {S : Set (X d)} {b : ℝ}

theorem assemble (Q : Block d) (ho : IsOpen S) (hb : IsBounded S)
    (hc : ∀ j, CanCover S b (Q.child j)) : CanCover S b Q := by
  classical
  choose ι inst L h using hc
  let _ : ∀ i, Fintype (ι i) := inst
  let Z (p : Sigma ι) := L p.1 p.2
  refine ⟨Sigma ι,inferInstance,Z,⟨?_,?_,?_,?_,?_⟩⟩
  · rintro ⟨i,j⟩
    exact ((h i).inside j).trans (Q.child_sub _)
  · rintro ⟨i,j⟩ ⟨a,c⟩ hne
    by_cases he : i = a
    · subst a
      exact (h i).pair (show j ≠ c from fun eq => hne (by rw [eq]))
    · exact (Q.child_disjoint he).mono ((h i).inside j) ((h a).inside c)
  · exact fun p => (h p.1).width p.2
  · rw [Fintype.sum_sigma,← Q.sum_occupied ho hb,Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => (h i).volume
  · intro u hu
    rw [Fintype.sum_sigma,Fintype.sum_sigma,← Q.sum_occupied ho hb,← Q.sum_cost ho hb hu,
      ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => (h i).loss u hu

theorem subdivide (hd : 2 ≤ d) (ho : IsOpen S) (hb : IsBounded S)
    (h1 : 1 ≤ b) (Q : Block d) (h2 : b ≤ Q.side) (hl : occupied S Q ≤ vol Q.region / 2) :
    CanCover S b Q := by
  classical
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (Q.side/b) (by norm_num : (1:ℝ) < 2)
  rw [div_lt_iff₀ (by linarith : 0 < b)] at hn
  induction n generalizing Q with
  | zero => simp only [pow_zero,one_mul] at hn; exact (not_lt.mpr h2 hn).elim
  | succ n ih =>
    by_cases hsmall : Q.side < 2*b
    · exact discard Q ho hb h1 h2 hsmall hl
    by_cases hgood : ∀ i, occupied S (Q.child i) ≤ vol (Q.child i).region / 2
    · apply assemble Q ho hb
      intro i
      apply ih _ _ (hgood i)
      · change Q.side / 2 < _
        rw [pow_succ] at hn
        linarith
      · change b ≤ Q.side / 2
        linarith
    · push Not at hgood
      obtain ⟨i,hi⟩ := hgood
      exact keep hd Q ho hb h1 h2 hl i hi

theorem enclosing (hd : 2 ≤ d) (hb : IsBounded S) (h1 : 1 ≤ b) :
    ∃ Q : Block d, b ≤ Q.side ∧ S ⊆ Q.region ∧ occupied S Q ≤ vol Q.region / 2 := by
  obtain ⟨D,hD,hl⟩ := hb.exists_pos_norm_le
  let r := 2*D + 2*vol S + b + 2
  have hv : 0 ≤ vol S := ENNReal.toReal_nonneg
  have hr : 1 ≤ r := by unfold r; linarith
  let Q : Block d := ⟨WithLp.toLp 2 fun _ => -(D+1), r, by linarith⟩
  have hs : S ⊆ Q.region := by
    intro x hx
    rw [Q.mem]
    intro i
    have h : |x i| ≤ D := (PiLp.norm_apply_le x i).trans (hl x hx)
    change -(D+1) < x i ∧ x i < -(D+1)+r
    unfold r
    constructor <;> linarith [(abs_le.mp h).1,(abs_le.mp h).2]
  refine ⟨Q, show b ≤ r by unfold r; linarith, hs, ?_⟩
  rw [occupied,inter_eq_self_of_subset_right hs,Q.volume_eq]
  have hpow := pow_le_pow_right₀ hr (show 1 ≤ d by omega)
  rw [pow_one] at hpow
  change vol S ≤ r^d / 2
  have : 2*vol S ≤ r := by unfold r; linarith
  linarith

/-- The dyadic partition needs only the measure of the occupied region and its
loss. It does not depend on a choice of test approximating the infimum. -/
theorem selection (hd : 2 ≤ d) (ho : IsOpen S) (hb : IsBounded S) (h1 : 1 ≤ b) :
    ∃ (ι : Type) (_ : Fintype ι) (L : ι → Block d),
      Pairwise (Disjoint on fun i => (L i).region) ∧ (∀ i, b ≤ (L i).side) ∧
      (∑ i, vol (L i).region) ≤ K d * vol S ∧
      vol S - (∑ i, occupied S (L i)) + b * (∑ i, (L i).side^(d-1)) ≤ budget d*b*loss S := by
  obtain ⟨Q,hq,hs,hl⟩ := enclosing hd hb h1
  obtain ⟨ι,inst,L,h⟩ := subdivide hd ho hb h1 Q hq hl
  have he : occupied S Q = vol S := by rw [occupied,inter_eq_self_of_subset_right hs]
  refine ⟨ι,inst,L,h.pair,h.width,h.volume.trans_eq (by rw [he]),?_⟩
  have hK : 0 < K d := by linarith [two_le_K d]
  have hpos : 0 < budget d*b := mul_pos (mul_pos hK (price_pos d)) (by linarith)
  rw [← div_le_iff₀' hpos]
  refine le_csInf ⟨_,0,(HeatDomain.testFunctions S).zero_mem,rfl⟩ ?_
  rintro _ ⟨u,hu,rfl⟩
  have hp := h.loss u hu
  rw [he] at hp
  rw [div_le_iff₀' hpos,cost_eq ho hb hu]
  exact hp.trans (mul_le_mul_of_nonneg_left (setIntegral_le_integral
     (density_integrable ho hb hu) (Eventually.of_forall (density_nonneg S u))) hpos.le)

end Geometry.Block
end Packing
