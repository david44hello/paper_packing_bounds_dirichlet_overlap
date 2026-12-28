-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Packing.Estimates
public import Packing.ScaleDeficit
public import Packing.Torsion

@[expose] public noncomputable section
open MeasureTheory Bornology Filter Set Topology
open scoped Function
namespace Packing

open scoped Pointwise
variable {d m : ℕ}

def CountScaling (d : ℕ) : Prop :=
  ∀ {U : Set (X d)}, IsOpen U → IsBounded U → ∀ {k : ℝ}, 0 < k →
    ∀ E : ℝ, N (dilate k U) E = N U (k^2 * E)

def TorsionScaling (d : ℕ) : Prop :=
  ∀ {U : Set (X d)}, IsOpen U → IsBounded U → ∀ {k : ℝ}, 0 < k →
    torsion (dilate k U) = k^(d+2) * torsion U

def CountSum (d : ℕ) : Prop :=
  ∀ {m : ℕ} {P : Fin m → Set (X d)}, (∀ i, IsOpen (P i)) → (∀ i, IsBounded (P i)) →
    Pairwise (Disjoint on P) → ∀ E : ℝ, (∑ i, N (P i) E) ≤ N (⋃ i, P i) E

theorem psi_nonneg (d : ℕ) {t : ℝ} (ht : 0 < t) (ht' : t < 1/32) : 0 ≤ psi d t := by
  unfold psi
  split
  · exact Real.sqrt_nonneg _
  · apply mul_nonneg ht.le
    apply Real.log_nonneg
    rw [le_div_iff₀ ht, one_mul]
    linarith [Real.add_one_le_exp 1]

theorem Extraction.finite (h : Extraction.Bound d) :
    ∃ C : ℝ, 0 < C ∧ ∀ {m : ℕ} (P : Fin m → Set (X d)),
    (∀ i, IsOpen (P i)) → (∀ i, IsBounded (P i)) →
    0 < totVol P → ∀ k : ℝ, 0 < k →
    ∃ F : Fin m → Set (X d), (∀ i, IsOpen (F i)) ∧ (∀ i, F i ⊆ P i) ∧
      Pairwise (Disjoint on F) ∧ ∀ ζ : ℝ, 0 < ζ → ζ < 1 / 2 →
        (∑ i, N (P i) (k ^ 2)) - C * ζ⁻¹ * overlap P ⊥ ^ (1 / (d : ℝ)) * totVol P * k ^ d ≤
          ∑ i, N (F i) (((1 + ζ) * k) ^ 2) := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C,hC,?_⟩
  intro m P ho hb hv k hk
  let Λ : AddSubgroup (X d) := ⊥
  have : Subsingleton Λ := by
    constructor
    intro x y
    exact Subtype.ext ((show (x : X d) = 0 from x.property).trans
      (show (y : X d) = 0 from y.property).symm)
  obtain ⟨F,hF,hsub,hpair,hcount⟩ := h P Λ inferInstance ho hb hv k hk
  refine ⟨F,hF,hsub,?_,fun ζ hζ hζ' => ?_⟩
  · intro i j hne
    have h' := @hpair (i,0) (j,0) (fun he => hne (congrArg Prod.fst he))
    simpa [Function.onFun,shift] using h'
  · rw [show ((1+ζ)*k)^2 = (1+ζ)^2*k^2 by ring]
    exact hcount ζ hζ hζ'

theorem scaled_nested (hd : 2 ≤ d) (hN : CountScaling d) (hT : TorsionScaling d)
    {C : ℝ} (hn : Shell.TorsionBound d C) {F S : Set (X d)}
    (ho : IsOpen F) (hs : IsOpen S) (hb : IsBounded S) (hsub : F ⊆ S)
    {q t : ℝ} (hq : 0 < q) (ht : 0 < t) (ht' : t < 1/32) :
    N F (q^2) ≤ N S ((1-t)*q^2) + deficit S ((1-t)*q^2) / (t*q^2) +
      C*t*psi d t*q^(d+2)*torsion F := by
  have hf := hb.subset hsub
  have h := hn (F := dilate q F) (S := dilate q S) (ho.smul₀ hq.ne') (hf.smul₀ q)
    (hs.smul₀ hq.ne') (hb.smul₀ q) (image_mono hsub) ht ht'
  rw [hN ho hf hq, mul_one, hN hs hb hq, mul_comm (q^2) (1-t),
    deficit_dilate (by omega) hs hb hq (hN hs hb hq) (by linarith), hT ho hf hq,
    div_div, mul_comm (q^2) t, ← mul_assoc (C*t*psi d t)] at h
  exact h

/-- The deduction retains the frequency increase and the full first-mean error. -/
theorem corollary_7_3_of_bounds (hd : 2 ≤ d) (hN : CountScaling d) (hT : TorsionScaling d)
    (hsum : CountSum d) (hex : Extraction.Bound d)
    {A : ℝ} (hA : 0 < A) (hn : Shell.TorsionBound d A) : Container d := by
  obtain ⟨D,hD,hex⟩ := Extraction.finite hex
  refine ⟨max A D, lt_of_lt_of_le hA (le_max_left _ _), ?_⟩
  intro m P S ho hb hv hs hbs hsub k ζ t hk hζ hζ' ht ht'
  let q := (1+ζ)*k
  have hq : 0 < q := by unfold q; positivity
  obtain ⟨F,hF,hFU,hpair,hcount⟩ := hex P ho hb hv k hk
  have hbF := fun i => (hb i).subset (hFU i)
  have hl := (hcount ζ hζ hζ').trans (hsum hF hbF hpair (q^2))
  have hle := scaled_nested hd hN hT hn (isOpen_iUnion hF) hs hbs
    (iUnion_subset (fun i => (hFU i).trans (hsub i))) hq ht ht'
  have htor : torsion (⋃ i, F i) ≤ ∑ i, torsion (P i) :=
    (torsion_union_le (by omega) hF hbF hpair).trans
      (Finset.sum_le_sum fun i _ => torsion_mono (by omega) (hF i) (ho i) (hb i) (hFU i))
  have hpsi := psi_nonneg d ht ht'
  have ht0 := torsion_nonneg (⋃ i, F i)
  have hα := overlap_nonneg P ⊥
  have h1 := sub_le_iff_le_add.mp (hl.trans hle)
  refine h1.trans ?_
  have hAD : A ≤ max A D := le_max_left _ _
  have hDD : D ≤ max A D := le_max_right _ _
  gcongr

end Packing
