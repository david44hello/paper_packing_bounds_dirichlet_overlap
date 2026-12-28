-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Section 3. Summation of m(s)/s² without logarithmic loss.
module
public import Packing.Stability.Blocks
public import Packing.Stability.Dyadic

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal Asymptotics
namespace Packing.Stability
open Classical
variable {d : ℕ} {F S : Set (X d)} {M : ℝ} {U : X d → ℝ}

namespace Radial
open Packing.Stability.Dyadic
variable {R b A : ℝ} {κ : Cutoffs} {i : ℕ}

def band (R b : ℝ) (i : ℕ) (I : Finset (Lattice d)) :=
  I.filter fun p => |dispersion R p| ∈ Ico (width b i) (2 * width b i) ∧
    |dispersion R p| < 1

/-- Lattice volume inputs proved in Tail. The high-frequency tail only involves the
transverse cutoff. The unrestricted ball bound may depend on M. -/
def Counts (d : ℕ) (κ : Cutoffs) (A : ℝ) : Prop :=
  ∀ M : ℝ, 0 < M → ∃ C : ℝ, 0 < C ∧ ∀ b ∈ Ioo (0 : ℝ) (1/8),
    ∃ m : ℕ, (m : ℝ) ≤ A * logFactor b ∧ 1 ≤ width b m ∧
    ∀ᶠ R in atTop, ∀ I : Finset (Lattice d), (∀ i ∈ I, dispersion R i ≤ 4 * (M+1)) →
      (I.card : ℝ) ≤ C * R^d ∧
      (∀ i ∈ Finset.range m, ((band R b i I).card : ℝ) ≤ A * R^d * width b i) ∧
      (∑ p ∈ I.filter (fun p => 1 ≤ |dispersion R p|),
        cutWeight κ R p / |dispersion R p|) ≤ A * R^d

theorem shell_upper (d : ℕ) (hb : b ∈ Ioo (0 : ℝ) (1/8)) {s : ℝ}
    (hs : width b i ≤ |s|) (hs' : |s| < 1) :
    densityWeight d b s ≤ (ratio ^ i + (logFactor b)⁻¹) / width b i := by
  have hp := hb.1
  have hq := ratio_mem.1
  have hw : 0 < width b i := by unfold width; positivity
  have hs0 := hw.trans_le hs
  have hl := logFactor_ge (show b ∈ Ioc (0 : ℝ) 1 from ⟨hb.1,by linarith [hb.2]⟩)
  have hl' := zero_lt_one.trans_le hl
  have hr : (b / |s|) ^ ((1:ℝ)/8) ≤ ratio^i := by
    apply le_of_pow_le_pow_left₀ (by decide : 8 ≠ 0) (by positivity)
    rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ b / |s|)]
    norm_num only [Nat.cast_ofNat, one_div, inv_mul_cancel₀ (by norm_num : (8:ℝ) ≠ 0),
      Real.rpow_one]
    exact (div_le_iff₀ hs0).mpr ((width_identity b i).symm.le.trans
      (mul_le_mul_of_nonneg_left hs (by positivity)))
  have hwt : weight d b |s| ≤ |s| * (ratio^i + (logFactor b)⁻¹) := by
    rw [weight,ite_eq_right (not_le.mpr hs')]
    split
    · rw [one_div (logFactor b)]
      exact (div_le_self (by positivity) (by norm_num : (1:ℝ) ≤ 2)).trans
        (mul_le_mul_of_nonneg_left (add_le_add hr le_rfl) hs0.le)
    · rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) hs0.le
  refine (div_le_div_of_nonneg_right hwt (sq_nonneg _)).trans ?_
  rw [show |s| * (ratio^i + (logFactor b)⁻¹) / |s|^2 =
    (ratio^i + (logFactor b)⁻¹) / |s| by field_simp]
  exact div_le_div_of_nonneg_left (by positivity) hw hs

def shellCost (A : ℝ) := A * ((1-ratio)⁻¹ + A)

theorem shellCost_pos (hA : 0 < A) : 0 < shellCost A := by
  have hq := sub_pos.mpr ratio_mem.2
  unfold shellCost
  positivity

theorem near_sum (I : Finset (Lattice d)) (hb : b ∈ Ioo (0 : ℝ) (1/8)) (hR : 0 < R)
    (hA : 0 < A) {m : ℕ} (hm : (m : ℝ) ≤ A * logFactor b) (hw : 1 ≤ width b m)
    (hi : ∀ p ∈ I, b ≤ deviation (wave R p))
    (hc : ∀ i ∈ Finset.range m, ((band R b i I).card : ℝ) ≤ A * R^d * width b i) :
    (∑ p ∈ I.filter (fun p => |dispersion R p| < 1), densityWeight d b (dispersion R p)) ≤
      shellCost A * R^d := by
  have hp := hb.1
  have hq := ratio_mem.1
  have hl := logFactor_ge (show b ∈ Ioc (0 : ℝ) 1 from ⟨hb.1,by linarith [hb.2]⟩)
  have hl' := zero_lt_one.trans_le hl
  let g (p : Lattice d) := densityWeight d b (dispersion R p)
  have hn (p) (h : p ∈ I) : 0 ≤ g p :=
    div_nonneg (weight_bounds d hb (hi p h)).1.le (sq_nonneg _)
  have hcell (i) (h : i ∈ Finset.range m) : (∑ p ∈ band R b i I, g p) ≤
      A * R^d * (ratio ^ i + (logFactor b)⁻¹) := by
    have hwi : 0 < width b i := by unfold width; positivity
    calc
      _ ≤ ∑ _p ∈ band R b i I, (ratio ^ i + (logFactor b)⁻¹) / width b i := by
        refine Finset.sum_le_sum fun p hmem => ?_
        obtain ⟨-,hh,hlt⟩ := Finset.mem_filter.mp hmem
        exact shell_upper d hb hh.1 hlt
      _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact (mul_le_mul_of_nonneg_right (hc i h) (by positivity :
          0 ≤ (ratio ^ i + (logFactor b)⁻¹) / width b i)).trans_eq (by field_simp)
  calc
    _ ≤ ∑ i ∈ Finset.range m, ∑ p ∈ band R b i I, g p := by
      unfold band
      simp_rw [Finset.sum_filter]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun p h => ?_
      split
      · rename_i hlt
        obtain ⟨i,hi',hi''⟩ := in_band m (hi p h) (hlt.trans_le hw)
        refine le_trans ?_ (Finset.single_le_sum (f := _) (fun _ _ => by
          split; exacts [hn p h, le_rfl]) hi')
        change |dispersion R p| ∈ Ico (width b i) (2 * width b i) at hi''
        rw [ite_eq_left ⟨hi'', hlt⟩]
      · exact Finset.sum_nonneg fun _ _ => by split; exacts [hn p h, le_rfl]
    _ ≤ ∑ i ∈ Finset.range m, A * R^d * (ratio^i + (logFactor b)⁻¹) :=
      Finset.sum_le_sum hcell
    _ ≤ _ := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, ← div_eq_mul_inv]
      have hg : (∑ i ∈ Finset.range m, ratio^i) ≤ (1-ratio)⁻¹ := by
        simpa [tsum_geometric_of_lt_one hq.le ratio_mem.2] using
          (hasSum_geometric_of_lt_one hq.le ratio_mem.2).summable.sum_le_tsum
            (Finset.range m) (fun i _ => pow_nonneg hq.le i)
      refine (mul_le_mul_of_nonneg_left (add_le_add hg ((div_le_iff₀ hl').mpr hm))
        (show 0 ≤ A * R^d by positivity)).trans_eq ?_
      unfold shellCost
      ring

theorem estimates (hA : 0 < A) (h : Counts d κ A) : RadialSums d κ (shellCost A + A) := by
  intro M hM
  obtain ⟨C,hC,hc⟩ := h M hM
  refine ⟨shellCost A + C, add_pos (shellCost_pos hA) hC, ?_⟩
  intro b hb
  obtain ⟨m,hm,hw,hr⟩ := hc b hb
  filter_upwards [hr, eventually_gt_atTop 0] with R hR hr'
  intro I hi hI
  obtain ⟨hcard,hband,htail⟩ := hR I hI
  have hnear := near_sum I hb hr' hA hm hw hi hband
  have htail' (i : Lattice d) (hi : 1 ≤ |dispersion R i|) :
      densityWeight d b (dispersion R i) = 1 / |dispersion R i| := by
    rw [densityWeight, weight, ite_eq_left hi]
    have := zero_lt_one.trans_le hi
    field_simp
  constructor
  · rw [← Finset.sum_filter_add_sum_filter_not I (fun p => |dispersion R p| < 1), add_mul]
    refine add_le_add (le_trans (Finset.sum_le_sum ?_) hnear) (le_trans ?_ htail)
    · intro i hmem
      have hpi := (Finset.mem_filter.mp hmem).1
      have hc' : cutWeight κ R i ≤ 1 := by
        unfold cutWeight
        exact pow_le_one₀ (κ.rangeP _).1 (κ.rangeP _).2
      exact mul_le_of_le_one_right
        (div_nonneg (weight_bounds d hb (hi i hpi)).1.le (sq_nonneg _)) hc'
    · simp only [not_lt]
      refine Finset.sum_le_sum fun i hmem => ?_
      rw [htail' _ (Finset.mem_filter.mp hmem).2, one_div, inv_mul_eq_div]
  · rw [← Finset.sum_filter_add_sum_filter_not I (fun p => |dispersion R p| < 1), add_mul]
    refine add_le_add hnear ?_
    simp only [not_lt]
    calc
      _ ≤ ∑ _p ∈ I.filter (fun i => 1 ≤ |dispersion R i|), (1:ℝ) := by
        refine Finset.sum_le_sum fun i hmem => ?_
        have h' := (Finset.mem_filter.mp hmem).2
        rw [htail' _ h']
        exact div_le_self zero_le_one h'
      _ ≤ _ := by
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
        exact (Nat.cast_le.mpr (Finset.card_filter_le _ _)).trans hcard

end Radial
end Packing.Stability
