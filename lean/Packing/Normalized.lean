-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Packing.Retained

@[expose] public noncomputable section
open MeasureTheory Bornology Filter Set Topology
open scoped Function
namespace Packing

namespace Retained
variable {d m : ℕ} {U S : Set (X d)} {P F : Fin m → Set (X d)}
  {α ρ k ζ q : ℝ}

def avg (F S : Set (X d)) (q : ℝ) :=
  N (dilate q F) 1 / (L d * vol (dilate q S))

theorem count_mono (hd : 1 ≤ d) {V : Set (X d)} (ho : IsOpen U) (hv : IsOpen V)
    (hb : IsBounded V) (hsub : U ⊆ V) (E : ℝ) : N U E ≤ N V E := by
  rcases U.eq_empty_or_nonempty with h|hne
  · rw [h,N,HeatDomain.count,ite_eq_left rfl]
    unfold N
    exact_mod_cast Nat.zero_le _
  have hvn := hne.mono hsub
  rw [N, N, HeatDomain.count, HeatDomain.count, ite_eq_right hne.ne_empty,
      ite_eq_right hvn.ne_empty, Nat.cast_le]
  refine ncard_le_ncard (fun j hj => (HeatDomain.eigenvalue_mono_domain hd ho hne hsub j).trans hj) ?_
  obtain ⟨M,hM⟩ := ((HeatDomain.eigenvalue_atTop hd hv hvn hb.measure_lt_top.ne
    ).eventually_gt_atTop E).exists_forall_of_atTop
  exact (Set.finite_lt_nat M).subset (fun i hi => lt_of_not_ge fun h => (not_lt.mpr hi) (hM i h))

private lemma scaled_field {V W f B : ℝ} {a : ℕ} (hV : 0 < V) (hk : 0 < k) (hq : 0 < q)
    (hW : (m : ℝ) * V ≤ 3*W) (hB : 0 ≤ B) (ha : q^a ≤ 3*k^a)
    (hf : f ≤ q^(d+a)*((m:ℝ)*B)) :
    f ≤ 9 * (k^a*B/V) * (q^d*W) := by
  refine hf.trans ?_
  rw [pow_add]
  calc
    _ ≤ q^d * (3*k^a) * ((m:ℝ)*B) := by gcongr
    _ = 3 * (k^a*B/V) * q^d * ((m:ℝ)*V) := by field_simp
    _ ≤ 3 * (k^a*B/V) * q^d * (3*W) := by gcongr
    _ = _ := by ring

namespace Family
variable (h : Family U S P F α)
include h

theorem avg_le (hd : 2 ≤ d) (hq : 0 < q) :
    avg (⋃ i, F i) S q ≤ avg S S q := by
  have he := h.scaled hq
  exact div_le_div_of_nonneg_right
    (count_mono (by omega) he.inner he.outer he.bounded he.sub 1)
    (mul_pos (L_pos _) he.positive).le

theorem scaled_fields (hd : 2 ≤ d) (hk : 0 < k) (hq : 0 < q) (hqk : q ≤ (3/2)*k)
    (e : X d) (he : ‖e‖ = 1) :
    let G := dilate q (⋃ i, F i)
    let V := vol (dilate q S)
    torsion G ≤ 9 * torsionArg U k * V ∧
    ∃ u : Fin m → X d, pieces G (fun i => dilate q (F i)) u ∧
      chords (fun i => dilate q (F i)) u ≤ 9 * chordArg U k e * V := by
  have hU := vol_pos h.op h.bd h.ne
  have hw := (div_le_iff₀ h.positive).mp h.upper
  dsimp only
  rw [Boxes.vol_scale S hq]
  constructor
  · exact scaled_field hU hk hq hw (torsion_nonneg U)
      (by nlinarith [mul_self_le_mul_self hq.le hqk] : q^2 ≤ 3*k^2) (h.torsion_le hd hq)
  · obtain ⟨u,hu,hc⟩ := h.chord_le hq e he
    refine ⟨u,hu,?_⟩
    simpa only [pow_one, chordArg] using scaled_field hU hk hq hw (chord_nonneg U e)
      (show q^1 ≤ 3*k^1 by nlinarith) hc

theorem extracted (hd : 2 ≤ d) (hk : 0 < k) (hζ : 0 < ζ) {A : ℝ} (hA : 0 < A)
    (hcount : (∑ i, N (P i) (k^2)) - A*ζ⁻¹*Packing.overlap P ⊥^(1/(d:ℝ))*totVol P*k^d ≤
      ∑ i, N (F i) (((1+ζ)*k)^2)) :
    ratio U k (fraction m U S) ≤ (1+ζ)^d * avg (⋃ i, F i) S ((1+ζ)*k) +
      (3*A/L d)*ζ⁻¹*α^(1/(d:ℝ)) := by
  have hU := vol_pos h.op h.bd h.ne
  have hS := h.positive
  have hL := L_pos d
  have hq : 0 < (1+ζ)*k := by positivity
  have hr := sub_le_iff_le_add.mp (hcount.trans (h.count_le hd hq))
  rw [h.sum_eq, h.copies.total h.op] at hr
  have hα := overlap_nonneg P ⊥
  have hα' := hα.trans h.overlap
  have hm := (div_le_iff₀ hS).mp h.upper
  have herr : A*ζ⁻¹*Packing.overlap P ⊥^(1/(d:ℝ))*((m:ℝ)*vol U)*k^d ≤
      A*ζ⁻¹*α^(1/(d:ℝ))*(3*vol S)*k^d := by
    have hu := h.overlap
    gcongr
  rw [ratio,fraction,avg, Boxes.vol_scale S hq, mul_pow (1+ζ)]
  have hfinal := hr.trans (add_le_add le_rfl herr)
  calc
    _ = (m:ℝ) * N U (k^2) / (L d * k^d * vol S) := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_right hfinal (by positivity : 0 ≤ L d * k^d * vol S)
    _ = _ := by field_simp

end Family
end Retained
end Packing
