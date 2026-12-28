-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Packing.Costs

@[expose] public noncomputable section
open MeasureTheory Bornology Filter Set Topology
open scoped Function
namespace Packing

namespace Retained
variable {d n m : ℕ} {U S : Set (X d)} {P F : Fin m → Set (X d)}
variable {α ρ k ζ q D b c C a H A K ε : ℝ}

/-- Bounds at a single product size. The error ε comes from the two product limits. -/
structure Approx (d : ℕ) (b c C a H A D M B Z α ζ ε ρ x X : ℝ) : Prop where
  inc : (X - A*ζ⁻¹*α^(1/(d:ℝ))) / (1+ζ)^d ≤ 1 - b*D + ε
  field : ∀ t : ℝ, 0 < t → t < 1/32 →
    (X - A*ζ⁻¹*α^(1/(d:ℝ))) / (1+ζ)^d ≤ 1-c*t+C*slow d t*(D+ε)+C*t*testCharge d t M B
  heat : (X - A*ζ⁻¹*α^(1/(d:ℝ))) / (1+ζ)^d ≤
    1-a*heatGain d Z + H*(D+α+ε+|x-ρ|)

def FiniteExtraction (d : ℕ) (A : ℝ) :=
  ∀ {m : ℕ} (P : Fin m → Set (X d)), (∀ i, IsOpen (P i)) → (∀ i, IsBounded (P i)) →
    0 < totVol P → ∀ k : ℝ, 0 < k →
    ∃ F : Fin m → Set (X d), (∀ i, IsOpen (F i)) ∧ (∀ i, F i ⊆ P i) ∧
      Pairwise (Disjoint on F) ∧ ∀ ζ : ℝ, 0 < ζ → ζ < 1/2 →
        (∑ i, N (P i) (k^2)) - A*ζ⁻¹*overlap P ⊥^(1/(d:ℝ))*totVol P*k^d ≤
          ∑ i, N (F i) (((1+ζ)*k)^2)

def rateLower (d : ℕ) (a : ℝ) := ∀ z u α : ℝ, 0 ≤ z → z ≤ 1 → 0 ≤ u → u ≤ 1 →
  0 ≤ α → 4/9*z - 2*α ≤ u → a*heatGain d z ≤ heatGain d u + 10*α

def fieldK (d : ℕ) (C K : ℝ) := C / L d * (K+10)
def heatK (d : ℕ) (H a K : ℝ) := H / L d * (K+1) + 20*a/L d

lemma fieldK_pos (d : ℕ) (hC : 0 < C) (hK : 0 < K) : 0 < fieldK d C K := by
  have := L_pos d
  unfold fieldK
  positivity

lemma heatK_pos (d : ℕ) (hH : 0 < H) (ha : 0 < a) (hK : 0 < K) : 0 < heatK d H a K := by
  have := L_pos d
  unfold heatK
  positivity

theorem approximation (hd : 2 ≤ d) (hF : finiteFiller d c C) (hC : 0 < C)
    (hS : ZeroEstimate d a H) (ha : 0 < a) (hH : 0 < H)
    {r : ℝ} (hrate : rateLower d r) (hA : 0 < A) (hext : FiniteExtraction d A)
    (hK : 0 < K) (hD : 0 ≤ D) (hε : 0 < ε)
    (hk : 0 < k) (hζ : 0 < ζ) (hζ' : ζ < 1/2) (hq : q = (1+ζ)*k)
    (hρ : 0 ≤ ρ) (ho : IsOpen U) (hb : IsBounded U) (hn : U.Nonempty)
    (hs : IsOpen S) (hsb : IsBounded S) (hv : 0 < vol S)
    (hP : copies U S P) (hα : overlap P ⊥ ≤ α) (hpos : 0 < fraction m U S)
    (hm : fraction m U S ≤ 3) (e : X d) (he : ‖e‖ = 1)
    (hi : avg S S q ≤ 1-b*D+ε) (he' : relativeCost S q ≤ K*D+ε) :
    Approx d b c (fieldK d C K) (a*r/L d) (heatK d H a K) (3*A/L d) D
      (torsionArg U k) (chordArg U k e) (relativeLoss U k ρ) α ζ ε ρ (fraction m U S)
      (ratio U k (fraction m U S)) := by
  subst q
  have hL := L_pos d
  have ha0 := (overlap_nonneg P ⊥).trans hα
  have hq : 0 < (1+ζ)*k := by positivity
  have hqk : (1+ζ)*k ≤ 3/2*k := mul_le_mul_of_nonneg_right (by linarith) hk.le
  have htot : 0 < totVol P := by
    rw [hP.total ho]
    simpa only [zero_mul] using (lt_div_iff₀ hv).mp hpos
  obtain ⟨F,hop,hsub,hpair,hcount⟩ := hext P (hP.opens ho)
    (fun i => hsb.subset (hP i).1) htot k hk
  have family : Family U S P F α :=
    ⟨ho,hb,hn,hs,hsb,hv,hP,hα,htot,hm,hop,hsub,hpair⟩
  have hle := (div_le_iff₀' (pow_pos (by positivity : 0 < 1+ζ) d)).mpr
    (sub_le_iff_le_add.mpr (family.extracted hd hk hζ hA (hcount ζ hζ hζ')))
  constructor
  · exact hle.trans ((family.avg_le hd hq).trans hi)
  · intro t ht ht'
    refine hle.trans ((family.filler hd hF hC hk hq hqk e he ht ht').trans ?_)
    have hsl := zero_lt_one.trans_le (slow_ge_one d hd ht (by linarith))
    have hz : 0 ≤ testCharge d t (torsionArg U k) (chordArg U k e) :=
      charge_nonneg ht ht' (div_nonneg (mul_nonneg (sq_nonneg _) (torsion_nonneg _)) ENNReal.toReal_nonneg)
        (div_nonneg (mul_nonneg hk.le (chord_nonneg _ _)) ENNReal.toReal_nonneg)
    have hh : K*D+ε ≤ (K+10)*(D+ε) := by nlinarith
    have hcoef : 9*C/L d ≤ fieldK d C K := by unfold fieldK; field_simp; nlinarith
    apply add_le_add
    · apply add_le_add le_rfl
      exact (mul_le_mul_of_nonneg_left (he'.trans hh)
        (show 0 ≤ C/L d * slow d t by positivity)).trans_eq (by unfold fieldK; ring)
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef ht.le) hz
  · refine hle.trans ((family.heat hd hS ha hrate hk hq hqk hρ).trans ?_)
    have hx := abs_nonneg (fraction m U S - ρ)
    have hh : K*D+ε ≤ (K+1)*(D+α+ε+|fraction m U S-ρ|) := by
      nlinarith [mul_nonneg hK.le (add_nonneg (add_nonneg ha0 hε.le) hx)]
    have ht1 := mul_le_mul_of_nonneg_left (he'.trans hh) (by positivity : 0 ≤ H/L d)
    have ht2 := mul_le_mul_of_nonneg_left (show 2*α+|fraction m U S-ρ| ≤
        2*(D+α+ε+|fraction m U S-ρ|) by linarith) (by positivity : 0 ≤ 10*a/L d)
    unfold heatK
    exact (add_le_add (add_le_add le_rfl ht1) ht2).trans_eq (by ring)

end Retained
end Packing
