-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Packing.Core

@[expose] public noncomputable section
open MeasureTheory Filter Topology
namespace Packing

private lemma integral_le_interval_support
    {a b c M : ℝ} {f : ℝ → ℝ}
    (hab : a < b) (hcb : c < b) (hM : 0 ≤ M)
    (hf : IntegrableOn f (Set.Ioo a b))
    (hbound : ∀ x ∈ Set.Ioo a b, f x ≤ M)
    (hzero : ∀ x ∈ Set.Ioo a b, x ≤ c → f x = 0) :
    (∫ x in Set.Ioo a b, f x) ≤ M * (b - c) := by
  let g : ℝ → ℝ := (Set.Ioo c b).indicator (fun _ => M)
  have hconst_cc :
      IntegrableOn (fun _ : ℝ => M) (Set.Icc a b) :=
    continuous_const.continuousOn.integrableOn_Icc
  have hconst :
      IntegrableOn (fun _ : ℝ => M) (Set.Ioo a b) :=
    hconst_cc.mono_set Set.Ioo_subset_Icc_self
  have hg : IntegrableOn g (Set.Ioo a b) := by
    exact Integrable.indicator hconst measurableSet_Ioo
  have hfg : ∀ x ∈ Set.Ioo a b, f x ≤ g x := by
    intro x hx
    by_cases hc : c < x
    · have hx' : x ∈ Set.Ioo c b := ⟨hc, hx.2⟩
      simpa [g, hx'] using hbound x hx
    · have hx' : x ∉ Set.Ioo c b := by
        intro h
        exact hc h.1
      have hf0 : f x = 0 := hzero x hx (le_of_not_gt hc)
      simp [g, hx', hf0]
  have hinter :
      Set.Ioo c b ∩ Set.Ioo a b = Set.Ioo (max a c) b := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Ioo, max_lt_iff]
    tauto
  calc
    (∫ x in Set.Ioo a b, f x) ≤
        ∫ x in Set.Ioo a b, g x :=
      setIntegral_mono_on hf hg measurableSet_Ioo hfg
    _ = (b - max a c) * M := by
      dsimp only [g]
      rw [integral_indicator measurableSet_Ioo, setIntegral_const]
      change
        (volume.restrict (Set.Ioo a b) (Set.Ioo c b)).toReal * M =
          (b - max a c) * M
      rw [Measure.restrict_apply measurableSet_Ioo, hinter,
        Real.volume_Ioo,
        ENNReal.toReal_ofReal (sub_nonneg.mpr (max_le hab.le hcb.le))]
    _ ≤ (b - c) * M :=
      mul_le_mul_of_nonneg_right
        (sub_le_sub_left (le_max_right a c) b) hM
    _ = M * (b - c) := mul_comm _ _

theorem tent_remainder {a b s : ℝ} (hab : a < b) (hs : 0 < s) :
    (∫ x in Set.Ioo a b, ((x-a) - min (x-a) (s*(b-a)*(b-x)))^2) ≤
      (b-a)^2/s := by
  let f : ℝ → ℝ :=
    fun x => ((x-a) - min (x-a) (s*(b-a)*(b-x)))^2
  change (∫ x in Set.Ioo a b, f x) ≤ (b-a)^2/s
  have hd : 0 < b - a := sub_pos.mpr hab
  have hcb : b - 1 / s < b := by
    have hpos : (0 : ℝ) < 1 / s := one_div_pos.mpr hs
    linarith
  have hcont : Continuous f := by
    dsimp only [f]
    fun_prop
  have hfi_cc : IntegrableOn f (Set.Icc a b) :=
    hcont.continuousOn.integrableOn_Icc
  have hfi : IntegrableOn f (Set.Ioo a b) :=
    hfi_cc.mono_set Set.Ioo_subset_Icc_self
  have hbound : ∀ x ∈ Set.Ioo a b, f x ≤ (b - a)^2 := by
    intro x hx
    have hmin :
        0 ≤ min (x - a) (s * (b - a) * (b - x)) :=
      le_min (sub_nonneg.mpr hx.1.le)
        (mul_nonneg (mul_nonneg hs.le hd.le)
          (sub_nonneg.mpr hx.2.le))
    have hrem :
        0 ≤ (x - a) - min (x - a) (s * (b - a) * (b - x)) :=
      sub_nonneg.mpr (min_le_left _ _)
    have hupper :
        (x - a) - min (x - a) (s * (b - a) * (b - x)) ≤ b - a := by
      linarith only [hmin, hx.2]
    dsimp only [f]
    simpa only [pow_two] using
      (mul_le_mul hupper hupper hrem hd.le)
  have hzero :
      ∀ x ∈ Set.Ioo a b, x ≤ b - 1 / s → f x = 0 := by
    intro x hx hxcut
    have hinv : 1 / s ≤ b - x := by
      linarith
    have hprod : 1 ≤ s * (b - x) := by
      calc
        (1 : ℝ) = s * (1 / s) := by
          field_simp [ne_of_gt hs]
        _ ≤ s * (b - x) :=
          mul_le_mul_of_nonneg_left hinv hs.le
    have hdom : x - a ≤ s * (b - a) * (b - x) := by
      calc
        x - a ≤ b - a := sub_le_sub_right hx.2.le a
        _ = (b - a) * 1 := by ring
        _ ≤ (b - a) * (s * (b - x)) :=
          mul_le_mul_of_nonneg_left hprod hd.le
        _ = s * (b - a) * (b - x) := by ring
    dsimp only [f]
    rw [min_eq_left hdom]
    simp
  calc
    (∫ x in Set.Ioo a b, f x) ≤
        (b - a)^2 * (b - (b - 1 / s)) :=
      integral_le_interval_support hab hcb (sq_nonneg (b - a))
        hfi hbound hzero
    _ = (b - a)^2 / s := by ring

end Packing
