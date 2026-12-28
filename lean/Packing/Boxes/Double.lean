-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Two independent directions of translation control the exceptional volume in a cover.
module
public import Packing.Core
public import Packing.Boxes.Strip
public import Packing.Boxes.Anchors

@[expose] public noncomputable section
open MeasureTheory Set Bornology Filter
open scoped Pointwise ENNReal Topology
namespace Packing.Boxes
variable {m : ℕ} {U : Set (X (m+1))} {v b k : ℝ}

open Metric
open scoped RealInnerProductSpace
variable {S : Set (X m)} {x y q r : X m} {R a c : ℝ}

lemma side_bound (hx : x ∈ thickening (2*R) S) (hy : y ∈ sidePatch S R q r)
    (he : x - y = a • q + c • r) (ha : |c| ≤ a) : 2*a < 5*R := by
  obtain ⟨u,n,hn,⟨hq,hr⟩,hd⟩ := hy
  have hxn : ⟪x,n⟫ < ⟪u,n⟫ + 2*R := lt_of_not_ge fun hh => hn.outside hh hx
  have ht := inner_dist hn.1 u y
  rw [dist_comm] at ht
  have h₁ := congrArg (fun z => ⟪z,n⟫) he
  simp only [inner_sub_left, inner_add_left, real_inner_smul_left] at h₁
  have h₂ := mul_le_mul_of_nonneg_left hq ((abs_nonneg _).trans ha)
  have h₃ : -(a) ≤ c * ⟪r,n⟫ := (abs_le.mp (show |c * ⟪r,n⟫| ≤ a by
    rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) hr).trans ha)).1
  linarith

lemma patch_swap (hx : x ∈ patch S R q r) : x ∈ patch S R r q :=
  ⟨⟨hx.1.1,hx.2⟩,hx.1.2⟩

lemma patch_bound (hx : x ∈ patch S R q r) (hy : y ∈ patch S R q r)
    (he : x - y = a • q + c • r) (ha : |c| ≤ |a|) : 2*|a| < 5*R := by
  rcases le_total 0 a with h|h
  · rw [abs_of_nonneg h] at ha ⊢
    exact side_bound hx.1.1 hy.1.2 he ha
  · rw [abs_of_nonpos h] at ha ⊢
    exact side_bound (c := -c) hy.1.1 hx.1.2 (by rw [← neg_sub x y,he]; module)
      (by simpa)

def offset (q r : X m) (R : ℝ) (i : ℕ × ℕ) :=
  (4*R*i.1) • q + (4*R*i.2) • r

lemma nat_gap {i j : ℕ} (hR : 0 < R) (h : i ≠ j) :
    4*R ≤ |4*R*j-4*R*i| := by
  have h' : (1:ℝ) ≤ |(j:ℝ)-i| := by
    rcases h.lt_or_gt with h|h
    · have h₁ : (i:ℝ)+1 ≤ j := by exact_mod_cast h
      exact (show (1:ℝ) ≤ (j:ℝ)-i by linarith).trans (le_abs_self _)
    · have h₁ : (j:ℝ)+1 ≤ i := by exact_mod_cast h
      exact (show (1:ℝ) ≤ -((j:ℝ)-i) by linarith).trans (neg_le_abs _)
  rw [← mul_sub,abs_mul,abs_of_pos (by positivity : 0 < 4*R)]
  exact le_mul_of_one_le_right (by positivity) h'

lemma patch_disjoint (hR : 0 < R) {i j : ℕ × ℕ} (hij : i ≠ j) :
    Disjoint (shift (patch S R q r) (offset q r R i))
      (shift (patch S R q r) (offset q r R j)) := by
  refine disjoint_left.mpr fun p hx hy => ?_
  let a := 4*R*j.1-4*R*i.1
  let c := 4*R*j.2-4*R*i.2
  have he : (p - offset q r R i) - (p - offset q r R j) = a • q + c • r := by
    unfold offset a c
    module
  change p - _ ∈ patch S R q r at hx hy
  have hor : 4*R ≤ |a| ∨ 4*R ≤ |c| := by
    by_cases h : i.1 = j.1
    · exact Or.inr (nat_gap hR (fun h₂ => hij (Prod.ext h h₂)))
    · exact Or.inl (nat_gap hR h)
  rcases le_total |c| |a| with h|h
  · have h' := patch_bound hx hy he h
    rcases hor with h₁|h₁ <;> linarith
  · rw [add_comm] at he
    have h' := patch_bound (patch_swap hx) (patch_swap hy) he h
    rcases hor with h₁|h₁ <;> linarith

lemma patch_volume (hm : 2 ≤ m) (hs : Usable S) (hR : 0 < R)
    {L : ℝ} (hL : 0 < L) (hq : ‖q‖ ≤ L) (hr : ‖r‖ ≤ L)
    {a : ℝ} (ha : 1 ≤ a) {P : Finset (X m)} (hc : ∀ x ∈ S, ∃ z ∈ P, dist x z ≤ a) :
    vol (patch S R q r) ≤ (8*R*L+2*R+1)^m * ballVol m * P.card * a^(m-2) := by
  let n := ⌊a⌋₊ + 1
  let I := Finset.range n ×ˢ Finset.range n
  let f := fun i => shift (patch S R q r) (offset q r R i)
  have hd : (I : Set (ℕ × ℕ)).PairwiseDisjoint f := fun _ _ _ _ hij => patch_disjoint hR hij
  have hb : IsBounded (patch S R q r) := hs.2.1.thickening.subset fun _ hx => hx.1.1
  have ht := pack_le I f hd
    (fun _ _ => shift_meas (patch_open S R q r).measurableSet _)
    (fun _ _ => shift_bd hb _) (a := vol (patch S R q r)) (fun _ _ => (shift_vol _ _).ge)
  let D := 8*R*L+2*R+1
  have ha' := zero_lt_one.trans_le ha
  have hsub : (⋃ i ∈ I, f i) ⊆ ⋃ z ∈ P, ball z (D*a) := by
    intro x hx
    obtain ⟨i,hi,hx⟩ := mem_iUnion₂.mp hx
    have hnorm (j : ℕ) (hj : j ∈ Finset.range n) (u : X m) (hu : ‖u‖ ≤ L) :
        ‖(4*R*j) • u‖ ≤ (4*R*a)*L := by
      have hj' : (j:ℝ) ≤ a := (Nat.cast_le.mpr (Nat.le_of_lt_succ
        (Finset.mem_range.mp hj))).trans (Nat.floor_le ha'.le)
      rw [norm_smul,Real.norm_of_nonneg (by positivity)]
      gcongr
    obtain ⟨hi₁,hi₂⟩ := Finset.mem_product.mp hi
    have hz : dist x (x-offset q r R i) ≤ 8*R*a*L := by
      rw [dist_eq_norm,sub_sub_cancel]
      exact (norm_add_le _ _).trans (by linarith only [hnorm _ hi₁ q hq, hnorm _ hi₂ r hr])
    obtain ⟨y,hy,hxy⟩ := mem_thickening_iff.mp hx.1.1
    obtain ⟨z,hzp,hyz⟩ := hc y hy
    refine mem_iUnion₂.mpr ⟨z,hzp,mem_ball.mpr ?_⟩
    unfold D
    linarith [dist_triangle x (x-offset q r R i) z, dist_triangle (x-offset q r R i) y z,
      mul_le_mul_of_nonneg_left ha hR.le]
  have hv : vol (⋃ i ∈ I, f i) ≤ P.card*((D*a)^m*ballVol m) := by
    apply (vol_mono hsub ((isBounded_biUnion_finset _).mpr fun _ _ => isBounded_ball)).trans
    apply (measureReal_biUnion_finset_le P _).trans
    change (∑ z ∈ P, vol (ball z (D*a))) ≤ _
    simp [ball_vol _ (show 0 < D*a by unfold D; positivity)]
  have hn : a ≤ (n:ℝ) := by simpa [n] using (Nat.lt_floor_add_one a).le
  have hc' : a^2 ≤ (I.card:ℝ) := by
    simp only [I,Finset.card_product,Finset.card_range,Nat.cast_pow,← sq]
    gcongr
  apply le_of_mul_le_mul_left _ (pow_pos ha' 2)
  apply ((mul_le_mul_of_nonneg_right hc' ENNReal.toReal_nonneg).trans ht).trans
  apply hv.trans_eq
  have he : a^m = a^(m-2)*a^2 := by rw [← pow_add, Nat.sub_add_cancel hm]
  rw [mul_pow, he]
  unfold D
  ring

/-- The cover estimate needed by §8 follows from the strip localization alone.
Every exceptional class can be copied on a two-dimensional grid. -/
lemma StripLocalization.cover {T : Hemisphere m} (h : StripLocalization T) (hm : 2 ≤ m) :
    CoverEstimate T := by
  intro s hs
  obtain ⟨R,ρ,C,hR,hρ,_,hC,hindex⟩ := h s hs
  have hR' : 0 < R := by linarith
  let η := (ρ/(8*R))^2/2
  let L := 8/η
  have hL : 0 < L := by unfold L η; positivity
  obtain ⟨P,hP,hnet⟩ := finite_net m L
  let I := P ×ˢ P
  let K := (8*R*L+2*R+1)^m*ballVol m
  have hK : 0 < K := by have := ballVol_pos m; unfold K; positivity
  refine ⟨1 + C*I.card*K, by positivity, ?_⟩
  intro S hu a ha F hf
  let B := fun p : X m × X m => patch S R p.1 p.2
  let Y := ⋃ p ∈ I, B p
  have hY : IsBounded Y := hu.2.1.thickening.subset
    (show Y ⊆ thickening (2*R) S from iUnion₂_subset fun _ _ _ hx => hx.1.1)
  have hM : MeasurableSet Y :=
    I.measurableSet_biUnion fun p _ => (patch_open S R p.1 p.2).measurableSet
  have hh : T.T S s ≤ C * vol Y := by
    apply hindex S hu Y hM hY
    intro x hx hn
    by_contra he
    obtain ⟨q,hq,r,hr,hqr⟩ := bad_patch hu hR' hρ (η := η) rfl hnet hx he
    exact hn (mem_iUnion₂.mpr ⟨(q,r),Finset.mem_product.mpr ⟨hq,hr⟩,hqr⟩)
  have hsum : vol Y ≤ I.card*(K*F.card*a^(m-2)) := by
    apply (measureReal_biUnion_finset_le I B).trans
    rw [← nsmul_eq_mul,← Finset.sum_const]
    refine Finset.sum_le_sum fun i hi => ?_
    obtain ⟨hq,hr⟩ := Finset.mem_product.mp hi
    exact patch_volume hm hu hR' hL (hP i.1 hq) (hP i.2 hr) ha hf
  have ha' := zero_lt_one.trans_le ha
  linarith only [hh,mul_le_mul_of_nonneg_left hsum hC.le,
    show 0 ≤ (F.card:ℝ)*a^(m-2) by positivity]

end Packing.Boxes
