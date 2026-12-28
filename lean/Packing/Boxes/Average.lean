-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Finite-block anchor averaging without measurable choices of packet lists.
module
public import Packing.Core
public import Packing.Boxes.Fine
public import Packing.Boxes.Motion
public import Packing.Boxes.Lists

@[expose] public noncomputable section
open MeasureTheory Set Bornology Filter
open scoped Pointwise ENNReal Topology
namespace Packing.Boxes
variable {m : ℕ} {U : Set (X (m+1))} {v b k : ℝ}

variable {D : Sides m b} {A : Frame m} {w ε l : ℝ} {q : ℕ}
variable {speed : Set (X m) → Finset (X m) → ℝ}

lemma exists_anchor {a : ℝ} (hl : 0 < l) {f : ℝ → ℝ} (hf : Integrable f)
    {E : ℝ → Prop} (he : ∀ᵐ x, E x) :
    ∃ x ∈ Ioc a (a+l), E x ∧ (∫ y in Ioc a (a+l), f y) ≤ l * f x := by
  let I := Ioc a (a+l)
  have hm : volume.real I = l := by rw [Real.volume_real_Ioc_of_le (by linarith), add_sub_cancel_left]
  have hn : volume.restrict I ≠ 0 := by
    intro hh
    have h0 := measureReal_restrict_apply_univ (μ := volume) I
    rw [hh, hm] at h0
    simp at h0
    exact hl.ne h0
  have he' : ∀ᵐ x ∂volume.restrict I, x ∈ I ∧ E x :=
    (ae_restrict_mem measurableSet_Ioc).and (ae_restrict_of_ae he)
  obtain ⟨x,hx,hx'⟩ := exists_notMem_null_average_le hn hf.integrableOn (ae_iff.mp he')
  have hpx : x ∈ I ∧ E x := not_not.mp hx
  refine ⟨x,hpx.1,hpx.2,?_⟩
  rw [setAverage_eq, hm, smul_eq_mul, inv_mul_le_iff₀ hl] at hx'
  exact hx'

def Cell (A : Frame m) (U : Set (X (m+1)))
    (speed : Set (X m) → Finset (X m) → ℝ) (w ε : ℝ)
    (g : ℝ → ℝ) (a b s : ℝ) : Prop :=
  ∃ (P : Finset (X m)) (h : ℝ → ℝ), Spaced w P ∧ IntegrableOn h (Ioc a b) ∧
    (∀ᵐ x ∂volume.restrict (Ioc a b), speed (slice A U x) P ≤ g x + h x) ∧
    (∫ x in Ioc a b, h x) + 2*ε*P.card ≤ -s

/-- Choose a representative attaining the mean in each coarse cell.
Outside the block the saving is nonpositive, so boundedness avoids an infinite grid. -/
lemma PhaseComparison.average (hp : PhaseComparison w ε speed)
    (h : Layout U v A D) (hq : Strict U q) (hl : 0 < l)
    {g f : ℝ → ℝ} (hg : Integrable g) (hf : Integrable f)
    (hem : ∀ x, x ∉ heights A U → g x = 0)
    (hoff : ∀ x, x ∉ heights A U → f x ≤ 0)
    (hcell : ∀ a x : ℝ, x ∈ Ioc a (a+l) → Convex ℝ (slice A U x) →
      Fits D (slice A U x) → Cell A U speed w ε g a (a+l) (l*f x)) :
    Real.pi*q ≤ (∫ x, g x) - ∫ x, f x := by
  obtain ⟨R,hR⟩ := (heights_bd h.bd A).exists_norm_le
  obtain ⟨n,hn⟩ := exists_nat_gt (max 0 ((2*R+1)/l))
  let a := fun i : ℕ => -R - 1 + i*l
  have ha (i) : a (i+1) = a i + l := by simp [a, add_mul, add_assoc]
  have ha' (i) : a i < a (i+1) := by rw [ha]; linarith
  have hi : heights A U ⊆ Ioc (a 0) (a n) := by
    intro x hx
    have hh := hR x hx
    rw [Real.norm_eq_abs, abs_le] at hh
    have hn' := (div_lt_iff₀ hl).mp ((le_max_right _ _).trans_lt hn)
    simp only [a, Nat.cast_zero, zero_mul, add_zero, mem_Ioc]
    constructor <;> linarith
  have hall (i) : Cell A U speed w ε g (a i) (a (i+1))
      (∫ y in Ioc (a i) (a (i+1)), f y) := by
    rw [ha]
    obtain ⟨x,hx,⟨hc,hd⟩,he⟩ := exists_anchor (a := a i) hl hf h.sections
    obtain ⟨P,H,h1,h2,h3,h4⟩ := hcell _ _ hx hc hd
    exact ⟨P,H,h1,h2,h3,h4.trans (neg_le_neg he)⟩
  unfold Cell at hall
  choose P H h1 h2 h3 h4 using hall
  have hh := hp.integrated h.op h.bd h.ne (h.sections.mono fun _ hx => hx.1) hq hg hem hl ha hi P H h1 h2 h3
  apply hh.trans
  rw [sub_eq_add_neg]
  apply add_le_add le_rfl
  apply (Finset.sum_le_sum (s := Finset.range n) fun i _ => h4 i).trans
  rw [Finset.sum_neg_distrib, neg_le_neg_iff]
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (a := a) (n := n)
    (fun _ _ => hf.intervalIntegrable)
  have han : a 0 ≤ a n := by simp [a, mul_nonneg (Nat.cast_nonneg n) hl.le]
  have hstep (i) := intervalIntegral.integral_of_le (f := f) (μ := volume) (ha' i).le
  simp_rw [hstep, intervalIntegral.integral_of_le han] at hsum
  rw [hsum, ← integral_indicator measurableSet_Ioc]
  apply integral_mono hf (hf.indicator measurableSet_Ioc)
  intro x
  by_cases hx : x ∈ Ioc (a 0) (a n)
  · rw [indicator_of_mem hx]
  · rw [indicator_of_notMem hx]
    exact hoff x (fun hmem => hx (hi hmem))

lemma Layout.base_integral (h : Layout U v A D) (e : ℝ) :
    Integrable (fun x => base (slice A U x) e) ∧
    (∫ x, base (slice A U x) e) = Real.pi*L (m+1)*vol U + axial A U * e := by
  obtain ⟨hi,he⟩ := slice_integral h.op.measurableSet h.bd A
  have hm := (heights_open h.op A).measurableSet
  have hh : Integrable ((heights A U).indicator (fun _ => e)) :=
    (integrable_indicator_iff hm).mpr (integrableOn_const (heights_bd h.bd A).measure_lt_top.ne)
  have hx (x) : base (slice A U x) e =
      Real.pi * L (m+1) * vol (slice A U x) + (heights A U).indicator (fun _ => e) x := by
    by_cases ht : x ∈ heights A U
    · rw [indicator_of_mem ht, base, ite_eq_right (ne_empty_iff_nonempty.mpr ht)]
    · rw [indicator_of_notMem ht, base, ite_eq_left (not_nonempty_iff_eq_empty.mp ht)]
  simp_rw [hx]
  refine ⟨(hi.const_mul _).add hh, ?_⟩
  rw [integral_add (hi.const_mul _) hh, integral_const_mul, he,
    integral_indicator_const e hm, smul_eq_mul, axial]

/-- The linear weight is at most one, and is positive only at eligible anchors. -/
def weight (A : Frame m) (U : Set (X (m+1))) (v : ℝ) (D : Sides m b) (x : ℝ) :=
  vol (slice A U x) / D.size - (heights A U).indicator (fun _ => v/2) x

lemma Layout.weight_integral (h : Layout U v A D) :
    Integrable (weight A U v D) ∧ v*axial A U/2 ≤ ∫ x, weight A U v D x := by
  obtain ⟨hi,he⟩ := slice_integral h.op.measurableSet h.bd A
  have hm := (heights_open h.op A).measurableSet
  have hh : Integrable ((heights A U).indicator (fun _ => v/2)) :=
    (integrable_indicator_iff hm).mpr (integrableOn_const (heights_bd h.bd A).measure_lt_top.ne)
  refine ⟨(hi.div_const _).sub hh, ?_⟩
  unfold weight
  rw [integral_sub (hi.div_const _) hh, integral_div, he, integral_indicator_const _ hm, smul_eq_mul]
  change v*axial A U/2 ≤ vol U/D.size - axial A U*(v/2)
  linarith [(le_div_iff₀ D.size_pos).mpr h.fills]

lemma weight_off {x : ℝ} (hx : x ∉ heights A U) (v : ℝ) (D : Sides m b) :
    weight A U v D x = 0 := by
  rw [weight, indicator_of_notMem hx, not_nonempty_iff_eq_empty.mp hx]
  simp [vol]

end Packing.Boxes
