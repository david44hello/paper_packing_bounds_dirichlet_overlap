-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Packing.CubeLimit
public import Packing.SpectralScale
public import Packing.OverlapOpt

@[expose] public noncomputable section
open MeasureTheory Bornology Filter Set Topology
open scoped Function
namespace Packing

open scoped Pointwise
variable {d : ℕ} {k ρ t c C : ℝ} {U : Set (X d)}

theorem gain_ranges (r : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    (0 < gain r u ∧ gain r u ≤ 1) ∧ (0 < chordGain r u ∧ chordGain r u ≤ 1) := by
  have h1 : 1 ≤ Real.log (Real.exp 1 + u) := by
    simpa using Real.log_le_log (Real.exp_pos 1) (le_add_of_nonneg_right hu)
  have h2 : 1 ≤ 1 + u := by linarith
  have h3 : 1 ≤ (1+u)^2 := one_le_pow₀ h2
  have h4 : 1 ≤ (1+u)*Real.log (Real.exp 1 + u) := one_le_mul_of_one_le_of_one_le h2 h1
  have h5 : 1 ≤ (1+u)*Real.log (Real.exp 1 + u)^2 :=
    one_le_mul_of_one_le_of_one_le h2 (one_le_pow₀ h1)
  have inv (a : ℝ) (ha : 1 ≤ a) : 0 < a⁻¹ ∧ a⁻¹ ≤ 1 :=
    ⟨inv_pos.mpr (zero_lt_one.trans_le ha), inv_le_one_of_one_le₀ ha⟩
  unfold gain chordGain
  split
  · exact ⟨inv _ h3, inv _ h3⟩
  · exact ⟨inv _ h4, inv _ h5⟩


theorem finite_cube (hd : 2 ≤ d) (hR : RigidCounts d) (hT : RigidTorsion d)
    (hB : ChordScaling d) (hsum : CountSum d) (hF : finiteFiller d c C)
    (hc : 0 < c) (hC : 0 < C) (ho : IsOpen U) (hb : IsBounded U) (hn : U.Nonempty)
    (hk : 0 < k) (e : X d) (he : ‖e‖ = 1) (ht : 0 < t) (ht' : t < 1/32)
    (hex : C * psi d t * torsionArg U k ≤ L d * c / 2 ∨
      C * chordRate d t * chordArg U k e ≤ L d * c / 2)
    (R : ℝ) (hr : 0 < R) {m : ℕ} (P : Fin m → Set (X d))
    (h : copies U (cube d R) P) (hp : Pairwise (Disjoint on P)) :
    (m : ℝ) * N U (k^2) ≤ L d * (k*R)^d * (1 - c*t/2) +
      C * slow d t * loss (cube d (k*R)) := by
  have h1 : 1 ≤ d := by omega
  have hV := vol_pos ho hb hn
  have hL := L_pos d
  have hs := cube_bounded d R
  have hvol := (h.bound ho hs hp).trans_eq (cube_vol d hr)
  have hN : CountScaling d := @count_dilate d h1
  have hts : TorsionScaling d := @torsion_dilate d h1
  obtain ⟨htor,u,hparts,hch⟩ := h.fields hd hts hT hB ho hb hs hp hk e he
  let F := dilate k (⋃ i, P i)
  have hsub : F ⊆ cube d (k*R) := by
    rw [← cube_dilate d hk]
    exact image_mono (iUnion_subset fun i => (h i).1)
  have hFo : IsOpen F := (isOpen_iUnion (h.opens ho)).smul₀ hk.ne'
  have hFb := (cube_bounded d _).subset hsub
  have hX := cube_vol d (mul_pos hk hr)
  have hgt : 0 < vol (cube d (k*R)) := by rw [hX]; positivity
  have hh := (h.count_le hN hR hsum ho hb hs hp hk).trans
    (hF F (cube d (k*R)) _ u hFo hFb (cube_open d _) (cube_bounded d _) hsub hgt hparts t ht ht')
  rw [hX] at hh
  have hcost : C * min (psi d t * torsion F) (chordRate d t * chords (fun i => dilate k (P i)) u) ≤
      L d * c / 2 * (k*R)^d := by
    rcases hex with hleft | hright
    · refine (mul_le_mul_of_nonneg_left (min_le_left _ _) hC.le).trans ?_
      rw [← mul_assoc]
      refine (mul_le_mul_of_nonneg_left htor (mul_nonneg hC.le (psi_nonneg d ht ht'))).trans ?_
      exact scale_cost (n := 2) hV hk hvol (by positivity) hleft
    · refine (mul_le_mul_of_nonneg_left (min_le_right _ _) hC.le).trans ?_
      rw [← mul_assoc, hch]
      refine scale_cost (n := 1) hV hk hvol (by positivity) ?_
      simpa only [pow_one, chordArg] using hright
  refine hh.trans ?_
  linarith only [mul_le_mul_of_nonneg_left hcost ht.le]

/-- Applying the lower-energy filler directly to large cubes avoids needing a separate
lattice-point remainder bound. The enclosing error vanishes by the resolvent limit. -/
theorem both_packing_bounds (hd : 2 ≤ d) (hR : RigidCounts d) (hT : RigidTorsion d)
    (hB : ChordScaling d) (hsum : CountSum d) (hF : Filler.Bound d) :
    TorsionPacking d ∧ ChordPacking d := by
  obtain ⟨c,C,hc,hC,hfill⟩ := hF
  obtain ⟨δ,hδ,hδ',hchoice⟩ := small_parameter d C (L d*c/2) hC (by have := L_pos d; positivity)
  have hstep {g : ℝ} (h : 0 < g ∧ g ≤ 1) : 0 < δ*g ∧ δ*g < 1/32 :=
    ⟨mul_pos hδ h.1, (mul_le_of_le_one_right hδ.le h.2).trans_lt hδ'⟩
  have hc' : 0 < c*δ/2 := by positivity
  constructor
  · refine ⟨c*δ/2,hc',?_⟩
    intro U ho hb hn ρ hρ k hk
    have hM := div_nonneg (mul_nonneg (sq_nonneg k) (torsion_nonneg U)) (vol_pos ho hb hn).le
    have ht := hstep (gain_ranges d hM).1
    let e : X d := EuclideanSpace.single ⟨0,by omega⟩ 1
    have he : ‖e‖ = 1 := by simp [e]
    rw [show c*δ/2 * gain d (torsionArg U k) = c*(δ * gain d (torsionArg U k))/2 by ring]
    exact cube_limit hd ho hb hn hk hρ
      (finite_cube hd hR hT hB hsum hfill hc hC ho hb hn hk e he ht.1 ht.2
        (Or.inl (hchoice _ hM).1))
  · refine ⟨c*δ/2,hc',?_⟩
    intro U ho hb hn ρ hρ k hk e he
    have hM := div_nonneg (mul_nonneg hk.le (chord_nonneg U e)) (vol_pos ho hb hn).le
    have ht := hstep (gain_ranges d hM).2
    rw [show c*δ/2 * chordGain d (chordArg U k e) =
      c*(δ * chordGain d (chordArg U k e))/2 by ring]
    exact cube_limit hd ho hb hn hk hρ
      (finite_cube hd hR hT hB hsum hfill hc hC ho hb hn hk e he ht.1 ht.2
        (Or.inr (hchoice _ hM).2))

end Packing
