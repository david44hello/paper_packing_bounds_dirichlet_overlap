-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Test filler loss using two cutoffs and bound both charges by the exceptional volume.
module
public import Packing.Core
public import Packing.Exterior.Volume

@[expose] public noncomputable section
open MeasureTheory Set Metric Filter Topology
open scoped ContDiff ENNReal
namespace Packing.Exterior
open Stability
open Packing.Geometry
variable {d : ℕ} {S C Q : Set (X d)} {b : ℝ} {g : X d → ℝ}

def angleSize (d : ℕ) := cutSize d (Real.pi/2) high
def fillSize (d : ℕ) := 1 + cutSize d 1 low

theorem angleSize_nn (d : ℕ) : 0 ≤ angleSize d := sq_nonneg _
theorem fillSize_pos (d : ℕ) : 0 < fillSize d := add_pos_of_pos_of_nonneg one_pos (sq_nonneg _)

theorem integral_supported {f : X d → ℝ} {a : ℝ}
    (hs : MeasurableSet S) (hb : Bornology.IsBounded S) (hi : Integrable f)
    (hle : ∀ x, f x ≤ a) (hz : ∀ x, x ∉ S → f x = 0) :
    (∫ x, f x) ≤ a * vol S := by
  have he : S.indicator f = f := by
    funext x
    by_cases hx : x ∈ S <;> simp [indicator,hx,hz]
  have hh := integral_mono (hi.integrableOn (s := S)) (integrableOn_const (C := a)
    hb.measure_lt_top.ne) hle
  rw [← integral_indicator hs, he, setIntegral_const, smul_eq_mul, mul_comm] at hh
  exact hh

theorem angle_charge (hc : IsOpen C) (hq : IsOpen Q) (hs : IsOpen S)
    (hb : Bornology.IsBounded Q) (hd : thickening b C ⊆ Q) (hp : 0 < b)
    (hg : ContDiff ℝ ∞ g) (hr : ∀ x, g x ∈ Icc (0:ℝ) 1)
    (hl : ∀ x y, |g x - g y| * b ≤ slope d * dist x y) :
    Integrable (gradSq (angle C g b)) ∧
    (∫ x, gradSq (angle C g b) x) ≤ angleSize d / b^2 * vol (layer S C Q g) := by
  have bounded := hb.subset ((self_subset_thickening hp C).trans hd)
  have hu : angle C g b ∈ HeatDomain.testFunctions Q := by
    have ht : tsupport (angle C g b) ⊆ Q := cut_sub hp hd _ high
    exact ⟨cut_diff bounded hp hg _ high, HasCompactSupport.of_support_subset_isCompact
      hb.isCompact_closure ((subset_tsupport _).trans (ht.trans subset_closure)), ht⟩
  refine ⟨int_grad hu, integral_supported (layer_meas hs hc hq hg.continuous)
    (hb.subset (layer_sub _ _ _ _)) (int_grad hu) (cut_size bounded hp hl _ high) ?_⟩
  intro x hx
  by_contra h
  obtain ⟨hy,hz⟩ := angle_support hp hd hg.continuous (fun y => (hr y).2) h
  rcases hz with hz|hz
  · exact hx (Or.inl hz)
  have hn : x ∉ bad S g := fun h' => hx (Or.inr ⟨h',hy⟩)
  by_cases hx' : x ∈ S
  · linarith [(good hn).1 hx', hz.2]
  · linarith [(good hn).2 hx', hz.1]

theorem filler_charge (hc : IsOpen C) (hq : IsOpen Q) (hs : IsOpen S)
    (hb : Bornology.IsBounded Q) (hd : thickening b C ⊆ Q) (hp : 1 ≤ b)
    (hg : ContDiff ℝ ∞ g) (hr : ∀ x, g x ∈ Icc (0:ℝ) 1)
    (hl : ∀ x y, |g x - g y| * b ≤ slope d * dist x y) :
    loss (filler Q g) ≤ fillSize d * vol (layer S C Q g) := by
  have bp : 0 < b := by linarith
  have bounded := hb.subset ((self_subset_thickening bp C).trans hd)
  have htest := filler_test bp hd bounded hb hg
  have ho := open_filler hq hg.continuous
  have hb' : Bornology.IsBounded (filler Q g) := hb.subset inter_subset_left
  refine (loss_cost htest).trans ?_
  rw [cost_eq ho hb' htest]
  refine integral_supported (layer_meas hs hc hq hg.continuous) (hb.subset (layer_sub _ _ _ _))
    (density_integrable ho hb' htest) ?_ ?_
  · intro x
    apply add_le_add
    · unfold err
      by_cases hx : x ∈ filler Q g
      · rw [indicator_of_mem hx]
        have he : edge C b x ∈ Icc (0:ℝ) 1 := smooth_mem isOpen_thickening bp x
        have hm : 0 ≤ test C g b x ∧ test C g b x ≤ 1 := by
          simp only [test, localCut, one_mul]
          exact ⟨mul_nonneg he.1 low.nonneg,
            (mul_le_of_le_one_right he.1 low.le_one).trans he.2⟩
        nlinarith [hm.1,hm.2]
      · rw [indicator_of_notMem hx]
        exact zero_le_one
    · exact (cut_size bounded bp hl 1 low x).trans
        (div_le_self (sq_nonneg _) (one_le_pow₀ hp))
  · intro x hx
    by_cases hq' : x ∈ Q
    · have hm : x ∈ C := by
        by_contra h
        exact hx (Or.inl ⟨hq',h⟩)
      have hg' := good (show x ∉ bad S g from fun hh => hx (Or.inr ⟨hh,hq'⟩))
      by_cases hx' : x ∈ S
      · have hi : 1/3 ≤ g x := by linarith [hg'.1 hx']
        have zn : x ∉ filler Q g := fun h => hi.not_gt h.2
        have hz : grad (test C g b) x = 0 := grad_const (test_zero_high C b hg.continuous hi)
        simp [density, err, hz, zn]
      · have hx1 := test_one bp (subset_closure hm) hg.continuous (hr x).1 (hg'.2 hx')
        have hz : grad (test C g b) x = 0 := grad_const hx1
        have hm' : x ∈ filler Q g := ⟨hq',show g x < 1/3 by linarith [hg'.2 hx']⟩
        simp [density, err, hz, hm', hx1.eq_of_nhds]
    · have hm : x ∉ filler Q g := fun h => hq' h.1
      have hz : grad (test C g b) x = 0 := grad_off htest.2.2 hm
      simp [density, err, hz, hm]

end Packing.Exterior
