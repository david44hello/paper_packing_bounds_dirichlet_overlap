-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Integrating the packet indices and paying for the bad centers.
module
public import Packing.Core
public import Packing.Boxes.Phase

@[expose] public noncomputable section
open MeasureTheory Set Bornology Filter
open scoped Pointwise ENNReal Topology
namespace Packing.Boxes
variable {m : ℕ} {U : Set (X (m+1))} {v b k : ℝ}

variable {D : Sides m b} {T : Hemisphere m} {w p τ η : ℝ}
  {S : Set (X m)} {P J : Finset (X m)}

open Classical in
def base (S : Set (X m)) (e : ℝ) : ℝ :=
  Real.pi * L (m+1) * vol S + if S = ∅ then 0 else e

def Packets.speed (F : Packets T p w τ) (S : Set (X m)) (P : Finset (X m)) :=
  F.tr S P + cost (F.B S P)

/-- Integrate (A2.7) on either side of the threshold. -/
lemma cost_split {f g : ℝ → ℝ} {a u t : ℝ} (ht : 0 < t) (hu : 0 ≤ u)
    (hf : IntegrableOn f (Ioc 0 2)) (hg : IntegrableOn g (Ioc 0 2))
    (hn : ∀ s > 0, 0 ≤ g s) (hl : ∀ s > 0, f s ≤ g s + u)
    (hr : ∀ s, t ≤ s → f s ≤ a) (ha : 0 ≤ a) :
    cost f ≤ cost g + 2*a + t*u := by
  let j := (Ioc 0 t).indicator fun _ => u
  have hj : Integrable j := (integrable_indicator_iff measurableSet_Ioc).mpr
    (integrableOn_const measure_Ioc_lt_top.ne)
  have hc : IntegrableOn (fun _ : ℝ => a) (Ioc 0 2) := integrableOn_const measure_Ioc_lt_top.ne
  have h : cost f ≤ ∫ s in Ioc 0 2, (g s + a) + j s := by
    apply integral_mono_ae hf ((hg.add hc).add hj.integrableOn)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    change f s ≤ g s + a + j s
    by_cases hst : s ≤ t
    · rw [show j s = u by simp [j, hs.1, hst]]
      linarith [hl s hs.1]
    · rw [show j s = 0 by simp [j, hst]]
      linarith [hn s hs.1, hr s (le_of_not_ge hst)]
  rw [integral_add (f := fun s => g s + a) (hg.add hc) hj.integrableOn, integral_add hg hc,
    setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by norm_num), sub_zero] at h
  have hj' : (∫ s in Ioc 0 2, j s) ≤ t*u := by
    apply (setIntegral_le_integral hj (Eventually.of_forall fun s =>
      indicator_nonneg (fun _ _ => hu) _)).trans_eq
    unfold j
    rw [integral_indicator_const _ measurableSet_Ioc,
      Real.volume_real_Ioc_of_le ht.le, sub_zero, smul_eq_mul]
  exact h.trans (add_le_add le_rfl hj')


lemma half_cost {g : ℝ → ℝ} (hg : IntegrableOn g (Ioc 0 2)) (hn : ∀ s > 0, 0 ≤ g s) :
    IntegrableOn (fun s => g (s/2)) (Ioc 0 2) ∧ cost (fun s => g (s/2)) ≤ 2*cost g := by
  have ht : (0:ℝ) ≤ 2 := by norm_num
  have hi : IntegrableOn g (Ioc 0 1) :=
    hg.mono_set (Ioc_subset_Ioc_right (by norm_num : (1:ℝ) ≤ 2))
  have hh := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hi
  constructor
  · rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
    convert hh.comp_mul_right (c := (2:ℝ)⁻¹) using 1
    · simp [div_eq_mul_inv]
    · norm_num
    · norm_num
  · unfold cost
    rw [← intervalIntegral.integral_of_le ht,intervalIntegral.integral_comp_div _ (by norm_num),
      zero_div, div_self (by norm_num : (2:ℝ) ≠ 0),intervalIntegral.integral_of_le zero_le_one,
      smul_eq_mul]
    apply mul_le_mul_of_nonneg_left _ ht
    apply setIntegral_mono_set hg
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs using hn _ hs.1
    · exact Eventually.of_forall (Ioc_subset_Ioc_right (by norm_num : (1:ℝ) ≤ 2))

/-- Integrate the two pointwise comparisons in the proof of A8.2. -/
lemma Packets.insert (F : Packets T p w τ) (S) (hs : Usable S) (P) (hp : Spaced w P)
    (J : Finset (X m)) (hj : J ⊆ P) :
    cost (F.B S P) ≤ 3*cost (F.B S J) + 36*F.ε*((P.card:ℝ)-J.card) := by
  have hJ : Spaced w J := Set.Pairwise.mono (show (J : Set (X m)) ⊆ P from hj) hp
  have hg := F.integ S hs J hJ
  have hf := F.integ S hs P hp
  have hn := F.nonneg S hs J hJ
  obtain ⟨hi,hhi⟩ := half_cost hg hn
  have he := F.eps.1
  have hc : (J.card : ℝ) ≤ P.card := by exact_mod_cast Finset.card_le_card hj
  have hu : 0 ≤ 3*((P.card:ℝ)-J.card) := by linarith
  have ht : 0 < 12*F.ε := by positivity
  have h := cost_split ht hu (hf.sub hi) hg hn (a := 0) (by
    intro s hpos
    change F.B S P s - F.B S J (s/2) ≤ _
    by_cases h : s < 12*F.ε
    · linarith [F.insert_low S hs P hp J hj s hpos h,hn (s/2) (by positivity)]
    · linarith [F.insert_high S hs P hp J hj s (le_of_not_gt h),hn s hpos])
    (fun s h => sub_nonpos.mpr (F.insert_high S hs P hp J hj s h)) le_rfl
  have hsub : cost (F.B S P - (fun s => F.B S J (s/2))) =
      cost (F.B S P) - cost (fun s => F.B S J (s/2)) := integral_sub hf hi
  rw [hsub] at h
  linarith only [h,hhi]

def SmallCost (T : Hemisphere m) (D : Sides m b) (η : ℝ) : Prop :=
  ∀ S, Usable S → Fits D S → cost (T.T S) ≤ η * D.H

def Exceptional (D : Sides m b) (v R ρ η : ℝ) : Prop :=
  ∀ S, Usable S → Fits D S → v * D.size / 4 ≤ vol S →
    ∃ Y : Set (X m), MeasurableSet Y ∧ IsBounded Y ∧
      (∀ x ∈ tube S R, x ∉ Y → FlatAt S R ρ x) ∧ vol Y ≤ η * D.H

/-- At a small section the declared good list must be empty. -/
def Retained (v : ℝ) (D : Sides m b) (w : ℝ) (S : Set (X m)) (J : Finset (X m)) : Prop :=
  (∀ z ∈ J, Good S w z) ∧ (J = ∅ ∨ v * D.size / 4 ≤ vol S)

open Classical in
lemma Packets.good_cost (F : Packets T p w τ) (ht : 0 < τ)
    (hv : 0 < v) (he : 0 < η)
    (hc : SmallCost T D (η/9)) (hx : Exceptional D v F.R F.ρ (η/9/F.C))
    (hs : Usable S) (hf : Fits D S) (hj : Spaced w J) (hr : Retained v D w S J) :
    cost (F.B S J) ≤ 12*τ*F.ε*J.card + (if S = ∅ then 0 else η*D.H/3) := by
  have hH := D.H_pos
  rcases hr.2 with rfl | hbig
  · rw [F.empty]
    by_cases hS : S = ∅
    · simp [hS, T.empty, cost]
    · simp only [hS, ↓reduceIte, Finset.card_empty, Nat.cast_zero, mul_zero, zero_add]
      linarith [hc S hs hf, mul_pos he hH]
  · have hS : S ≠ ∅ := by
      intro hh
      rw [hh, show vol (∅ : Set (X m)) = 0 by simp [vol]] at hbig
      exact (not_lt_of_ge hbig) (div_pos (mul_pos hv D.size_pos) (by norm_num))
    obtain ⟨Y,hm,hb,hy,hy'⟩ := hx S hs hf hbig
    have hloc := F.localize S hs J hj hr.1 Y hm hb hy
    have hε := F.eps.1
    have hC := F.pos
    have hyc : F.C * vol Y ≤ η/9 * D.H := by
      apply (mul_le_mul_of_nonneg_left hy' hC.le).trans_eq
      field_simp
    have h := cost_split (t := 4*τ*F.ε) (by positivity) (u := 3*J.card) (by positivity)
      (F.integ S hs J hj) (T.integ S hs) (T.nonneg S hs) (F.rank S hs J hj)
      (a := F.C * vol Y) (fun s hts =>
        (F.anti S hs J hj (show 0 < 4*τ*F.ε by positivity)
          (show 0 < s from lt_of_lt_of_le (by positivity) hts) hts).trans hloc)
      (mul_nonneg hC.le ENNReal.toReal_nonneg)
    rw [ite_eq_right hS]
    linarith [hc S hs hf]

/-- The speed bound of §8 with the localized remainder supported on occupied heights. -/
lemma Packets.list_bound (F : Packets T p w τ) (ht : 0 < τ)
    (hp' : p ≤ 1) (htp : 36*τ ≤ p/2) (hv : 0 < v) (he : 0 < η)
    (hc : SmallCost T D (η/9)) (hx : Exceptional D v F.R F.ρ (η/9/F.C))
    (hs : Usable S) (hf : Fits D S) (hP : Spaced w P)
    (hj : J ⊆ P) (hr : Retained v D w S J) :
    F.speed S P ≤ base S (η*D.H) - F.ε*p*P.card/2 +
      37*F.ε*((P.card : ℝ)-J.card) := by
  have hJ : Spaced w J := Set.Pairwise.mono (show (J : Set (X m)) ⊆ P from hj) hP
  have h := F.good_cost ht hv he hc hx hs hf hJ hr
  have htr := F.trace S hs P hP J hj hr.1
  have hi := F.insert S hs P hP J hj
  have hε := F.eps.1
  have hle : (J.card : ℝ) ≤ P.card := by exact_mod_cast Finset.card_le_card hj
  have h1 := mul_le_mul_of_nonneg_right htp (show 0 ≤ F.ε*J.card by positivity)
  have h2 := mul_nonneg (show 0 ≤ 1-p/2 by linarith)
    (mul_nonneg hε.le (sub_nonneg.mpr hle))
  unfold speed base
  split_ifs at * <;> linarith

end Packing.Boxes
