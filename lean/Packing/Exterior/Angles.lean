-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Specify the retained and discarded branches and the domains of the filler tests.
module
public import Packing.Core
public import Packing.Exterior.Cutoffs

@[expose] public noncomputable section
open MeasureTheory Set Metric Filter Topology
open scoped ContDiff ENNReal
namespace Packing.Exterior
open Stability
open Filler
variable {d : ℕ} {C Q F S : Set (X d)} {b : ℝ} {g : X d → ℝ} {x : X d}

def kept (F Q : Set (X d)) (g : X d → ℝ) := F ∩ Q ∩ {x | 1/3 < g x}
def filler (Q : Set (X d)) (g : X d → ℝ) := Q ∩ {x | g x < 1/3}
def outside (C : Set (X d)) (g : X d → ℝ) := (closure C)ᶜ ∪ {x | g x < 2/3}

theorem open_kept (hf : IsOpen F) (hq : IsOpen Q) (hg : Continuous g) : IsOpen (kept F Q g) :=
  (hf.inter hq).inter (isOpen_lt continuous_const hg)
theorem open_filler (hq : IsOpen Q) (hg : Continuous g) : IsOpen (filler Q g) :=
  hq.inter (isOpen_lt hg continuous_const)
theorem open_outside (C : Set (X d)) (hg : Continuous g) : IsOpen (outside C g) :=
  isClosed_closure.isOpen_compl.union (isOpen_lt hg continuous_const)
theorem sep (F Q : Set (X d)) (g : X d → ℝ) : Disjoint (kept F Q g) (filler Q g) :=
  disjoint_left.mpr fun _ hl hr => (show 1/3 < g _ from hl.2).not_ge (show g _ ≤ 1/3 from le_of_lt hr.2)

theorem angle_zero (C : Set (X d)) (b : ℝ) (hg : Continuous g) (hx : g x ≤ 1/3) :
    angle C g b =ᶠ[𝓝 x] 0 := by
  apply cut_zero hg
  rw [Real.dist_eq]
  change 7/12 < _
  linarith [neg_le_abs (g x - 1)]

theorem angle_one (hp : 0 < b) (hc : x ∈ closure C) (hg : Continuous g)
    (hx : 2/3 ≤ g x) (hx' : g x ≤ 1) :
    angle C g b =ᶠ[𝓝 x] fun _ => Real.pi / 2 := by
  apply cut_const hp hc hg
  rw [mem_ball,Real.dist_eq,abs_lt]
  change - (5/12 : ℝ) < _ ∧ _ < 5/12
  constructor <;> linarith

theorem test_zero_high (C : Set (X d)) (b : ℝ) (hg : Continuous g) (hx : 1/3 ≤ g x) :
    test C g b =ᶠ[𝓝 x] 0 := by
  apply cut_zero hg
  rw [Real.dist_eq, sub_zero]
  change 1/4 < _
  linarith [le_abs_self (g x)]

theorem test_one (hp : 0 < b) (hc : x ∈ closure C) (hg : Continuous g)
    (hx : 0 ≤ g x) (hx' : g x < 1/8) :
    test C g b =ᶠ[𝓝 x] fun _ => 1 := by
  apply cut_const hp hc hg
  rw [mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg hx]
  exact hx'

theorem keep_sub (hp : 0 < b) (hd : thickening b C ⊆ Q) (hg : Continuous g) :
    F ∩ tsupport (waveS (angle C g b)) ⊆ kept F Q g := by
  rintro x ⟨hf,hx⟩
  have ht : x ∈ tsupport (angle C g b) := by
    by_contra h
    refine notMem_tsupport_iff_eventuallyEq.mpr ?_ hx
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp h] with y hy
    simp [waveS,hy]
  exact ⟨⟨hf,cut_sub hp hd _ high ht⟩, lt_of_not_ge fun he =>
    (notMem_tsupport_iff_eventuallyEq.mpr (angle_zero C b hg he)) ht⟩

theorem outside_sub (hp : 0 < b) (C : Set (X d)) (hg : Continuous g) (hr : ∀ x, g x ≤ 1) :
    tsupport (waveC (angle C g b)) ⊆ outside C g := by
  intro x hx
  by_cases hc : x ∈ closure C
  · right
    change g x < 2/3
    apply lt_of_not_ge
    intro h
    refine notMem_tsupport_iff_eventuallyEq.mpr ?_ hx
    filter_upwards [angle_one hp hc hg h (hr x)] with y hy
    simp [waveC, hy]
  exact Or.inl hc

theorem filler_test (hp : 0 < b) (hd : thickening b C ⊆ Q)
    (hc : Bornology.IsBounded C) (hq : Bornology.IsBounded Q) (hg : ContDiff ℝ ∞ g) :
    test C g b ∈ HeatDomain.testFunctions (filler Q g) := by
  have hs : tsupport (test C g b) ⊆ Q := cut_sub hp hd _ low
  refine ⟨cut_diff hc hp hg _ low,
    HasCompactSupport.of_support_subset_isCompact hq.isCompact_closure
      ((subset_tsupport _).trans (hs.trans subset_closure)), fun y hy => ⟨hs hy,?_⟩⟩
  exact lt_of_not_ge fun h => notMem_tsupport_iff_eventuallyEq.mpr
    (test_zero_high C b hg.continuous h) hy

theorem grad_const {u : X d → ℝ} {a : ℝ} (hu : u =ᶠ[𝓝 x] fun _ => a) :
    gradSq u x = 0 := by simp [gradSq,hu.fderiv_eq]

theorem grad_off {u : X d → ℝ} (hu : tsupport u ⊆ Q) (hx : x ∉ Q) :
    gradSq u x = 0 := by
  have hn : x ∉ tsupport u := fun hh => hx (hu hh)
  simp [gradSq, fderiv_of_notMem_tsupport ℝ hn]

theorem angle_support (hp : 0 < b) (hd : thickening b C ⊆ Q)
    (hg : Continuous g) (hr : ∀ x, g x ≤ 1) (hx : gradSq (angle C g b) x ≠ 0) :
    x ∈ Q ∧ (x ∈ Q \ C ∨ g x ∈ Icc (1/3) (2/3)) := by
  have hq : x ∈ Q := by
    by_contra h
    exact hx (grad_off (cut_sub hp hd _ high) h)
  refine ⟨hq,?_⟩
  by_cases hc : x ∈ C
  · right
    exact ⟨le_of_not_gt fun h => hx (grad_const (angle_zero C b hg h.le)),
      le_of_not_gt fun h => hx (grad_const (angle_one hp (subset_closure hc) hg h.le (hr x)))⟩
  exact Or.inl ⟨hq,hc⟩

end Packing.Exterior
