-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Packing.HeatComparison
public import Packing.Base

@[expose] public noncomputable section
open MeasureTheory Bornology Filter Set Topology
open scoped Function
namespace Packing

namespace Retained
variable {d m : ℕ} {U S : Set (X d)} {P F : Fin m → Set (X d)} {α ρ k q c C : ℝ}

def relativeCost (S : Set (X d)) (q : ℝ) := loss (dilate q S) / vol (dilate q S)

def ZeroEstimate (d : ℕ) (c C : ℝ) : Prop :=
  ∀ {F S : Set (X d)}, IsOpen F → IsBounded F → IsOpen S → IsBounded S → F ⊆ S →
    0 < vol S → N F 1 ≤ L d*vol S - c*vol S*heatGain d (Stability.z F S) + C*loss S

def testCharge (d : ℕ) (t M B : ℝ) := min (psi d t*M) (chordRate d t*B)

theorem charge_nonneg {t M B : ℝ} (ht : 0 < t) (ht' : t < 1/32)
    (hm : 0 ≤ M) (hb : 0 ≤ B) : 0 ≤ testCharge d t M B :=
  le_min (mul_nonneg (psi_nonneg d ht ht') hm) (mul_nonneg (chordRate_nonneg d ht) hb)

namespace Family
variable (h : Family U S P F α)
include h

theorem filler (hd : 2 ≤ d) (hF : finiteFiller d c C) (hC : 0 < C)
    (hk : 0 < k) (hq : 0 < q) (hqk : q ≤ 3/2*k)
    (e : X d) (he : ‖e‖ = 1) {t : ℝ} (ht : 0 < t) (ht' : t < 1/32) :
    avg (⋃ i, F i) S q ≤ 1 - c*t + C / L d * slow d t * relativeCost S q +
      9*C/L d*t*testCharge d t (torsionArg U k) (chordArg U k e) := by
  obtain ⟨htor,u,hp,hch⟩ := h.scaled_fields hd hk hq hqk e he
  have hs := h.scaled hq
  let G := dilate q (⋃ i, F i)
  let V := vol (dilate q S)
  have hv : 0 < V := hs.positive
  have hL := L_pos d
  have hfield : min (psi d t * torsion G) (chordRate d t * chords (fun i => dilate q (F i)) u) ≤
      (9*V)*testCharge d t (torsionArg U k) (chordArg U k e) := by
    rw [testCharge,mul_min_of_nonneg _ _ (by positivity)]
    refine min_le_min ?_ ?_
    · exact (mul_le_mul_of_nonneg_left htor (psi_nonneg d ht ht')).trans_eq (by ring)
    · exact (mul_le_mul_of_nonneg_left hch (chordRate_nonneg d ht)).trans_eq (by ring)
  have hh := hF G _ _ u hs.inner hs.inner_bounded hs.outer hs.bounded hs.sub hs.positive hp t ht ht'
  rw [avg,div_le_iff₀ (mul_pos hL hv)]
  refine (hh.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hfield (mul_pos hC ht).le))).trans_eq ?_
  unfold relativeCost
  dsimp only [V] at hv ⊢
  field_simp

theorem heat (_hd : 2 ≤ d) (hS : ZeroEstimate d c C) (hc : 0 < c)
    {a : ℝ} (hrate : ∀ z u α : ℝ, 0 ≤ z → z ≤ 1 → 0 ≤ u → u ≤ 1 → 0 ≤ α →
      4/9*z - 2*α ≤ u → a*heatGain d z ≤ heatGain d u + 10*α)
    (hk : 0 < k) (hq : 0 < q) (hqk : q ≤ 3/2*k) (hr : 0 ≤ ρ) :
    avg (⋃ i, F i) S q ≤ 1 - c*a/L d * heatGain d (relativeLoss U k ρ) +
      C/L d * relativeCost S q + (10*c/L d)*(2*α + |fraction m U S-ρ|) := by
  have hs := h.scaled hq
  have hz := Z_unit h.op h.bd h.ne hk hr
  have hu := hs.z_mem
  have ha := (overlap_nonneg P ⊥).trans h.overlap
  have hm := hrate _ _ _ hz.1 hz.2 hu.1 hu.2 (by positivity) (h.lower hk hq hqk ρ)
  have hle := hS hs.inner hs.inner_bounded hs.outer hs.bounded hs.sub hs.positive
  have hL := L_pos d
  have hv := hs.positive
  rw [avg,div_le_iff₀ (mul_pos hL hv),relativeCost]
  apply hle.trans
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hm (mul_pos hc hv).le]

end Family
end Retained
end Packing
