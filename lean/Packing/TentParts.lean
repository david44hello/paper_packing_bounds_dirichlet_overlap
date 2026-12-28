-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Packing.Core

@[expose] public noncomputable section
open MeasureTheory Filter Topology
namespace Packing

private theorem affine_parts_on_Ioc {a b : ℝ} (hab : a ≤ b)
    (c k : ℝ) (f : ℝ → ℂ) (hf : ContDiff ℝ 1 f) :
    IntegrableOn (fun x => (c * x + k) • deriv f x) (Set.Ioc a b) ∧
    IntegrableOn (fun x => c • f x) (Set.Ioc a b) ∧
    (∫ x in Set.Ioc a b, (c * x + k) • deriv f x) =
      ((c * b + k) • f b - (c * a + k) • f a) -
        (∫ x in Set.Ioc a b, c • f x) := by
  have haff : Continuous (fun x : ℝ => c * x + k) :=
    (continuous_const.mul continuous_id).add continuous_const
  have h₁ : Continuous (fun x : ℝ => (c * x + k) • deriv f x) :=
    haff.smul hf.continuous_deriv_one
  have h₂ : Continuous (fun x : ℝ => c • f x) :=
    (continuous_const : Continuous (fun _ : ℝ => c)).smul hf.continuous
  have hi₁ : IntegrableOn (fun x => (c * x + k) • deriv f x) (Set.Ioc a b) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp
      (h₁.intervalIntegrable a b)
  have hi₂ : IntegrableOn (fun x => c • f x) (Set.Ioc a b) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp
      (h₂.intervalIntegrable a b)
  refine ⟨hi₁, hi₂, ?_⟩
  have hdf : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hderiv (x : ℝ) :
      HasDerivAt (fun y : ℝ => (c * y + k) • f y)
        (c • f x + (c * x + k) • deriv f x) x := by
    have h :=
      (((hasDerivAt_id x).const_mul c).add_const k).smul
        (hdf x).hasDerivAt
    have heq :
        ((fun y : ℝ => c * id y + k) • f) =
          (fun y : ℝ => (c * y + k) • f y) := by
      rfl
    rw [heq] at h
    simpa only [id_eq, mul_one, one_mul, add_comm] using h
  have hparts :
      (∫ x in a..b, c • f x + (c * x + k) • deriv f x) =
        (c * b + k) • f b - (c * a + k) • f a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => hderiv x) ((h₂.add h₁).intervalIntegrable a b)
  rw [intervalIntegral.integral_add
    (h₂.intervalIntegrable a b) (h₁.intervalIntegrable a b)] at hparts
  simp only [intervalIntegral.integral_of_le hab] at hparts
  apply eq_sub_iff_add_eq.mpr
  simpa only [add_comm] using hparts

private theorem integral_Ioc_split {a w b : ℝ}
    (haw : a ≤ w) (hwb : w ≤ b)
    (g g₁ g₂ : ℝ → ℂ)
    (h₁ : ∀ x ∈ Set.Ioc a w, g x = g₁ x)
    (h₂ : ∀ x ∈ Set.Ioc w b, g x = g₂ x)
    (hi₁ : IntegrableOn g₁ (Set.Ioc a w))
    (hi₂ : IntegrableOn g₂ (Set.Ioc w b)) :
    (∫ x in Set.Ioc a b, g x) =
      (∫ x in Set.Ioc a w, g₁ x) +
        (∫ x in Set.Ioc w b, g₂ x) := by
  have he₁ : g =ᵐ[volume.restrict (Set.Ioc a w)] g₁ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact h₁ x hx
  have he₂ : g =ᵐ[volume.restrict (Set.Ioc w b)] g₂ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact h₂ x hx
  have hg₁ : IntegrableOn g (Set.Ioc a w) :=
    Integrable.congr hi₁ he₁.symm
  have hg₂ : IntegrableOn g (Set.Ioc w b) :=
    Integrable.congr hi₂ he₂.symm
  have hd : Disjoint (Set.Ioc a w) (Set.Ioc w b) := by
    apply Set.disjoint_left.mpr
    intro x hx₁ hx₂
    exact (not_lt_of_ge hx₁.2) hx₂.1
  have hu : Set.Ioc a w ∪ Set.Ioc w b = Set.Ioc a b := by
    ext x
    simp only [Set.mem_union, Set.mem_Ioc]
    constructor
    · rintro (⟨hax, hxw⟩ | ⟨hwx, hxb⟩)
      · exact ⟨hax, hxw.trans hwb⟩
      · exact ⟨lt_of_le_of_lt haw hwx, hxb⟩
    · rintro ⟨hax, hxb⟩
      by_cases hxw : x ≤ w
      · exact Or.inl ⟨hax, hxw⟩
      · exact Or.inr ⟨lt_of_not_ge hxw, hxb⟩
  calc
    (∫ x in Set.Ioc a b, g x) =
        ∫ x in Set.Ioc a w ∪ Set.Ioc w b, g x := by rw [hu]
    _ = (∫ x in Set.Ioc a w, g x) +
        (∫ x in Set.Ioc w b, g x) :=
      setIntegral_union hd measurableSet_Ioc hg₁ hg₂
    _ = (∫ x in Set.Ioc a w, g₁ x) +
        (∫ x in Set.Ioc w b, g₂ x) := by
      rw [integral_congr_ae he₁, integral_congr_ae he₂]

theorem tent_parts {a b s : ℝ} (hab : a < b) (hs : 0 < s)
    (f : ℝ → ℂ) (hf : ContDiff ℝ 1 f) :
    (∫ x in Set.Ioo a b, (min (x-a) (s*(b-a)*(b-x))) • deriv f x) =
    -(∫ x in Set.Ioo a b, (if x-a ≤ s*(b-a)*(b-x) then (1:ℝ) else -(s*(b-a))) • f x) := by
  let c : ℝ := s * (b - a)
  have hc : 0 < c := mul_pos hs (sub_pos.mpr hab)
  have hden : 0 < 1 + c := by linarith
  let w : ℝ := b - (b - a) / (1 + c)
  have hquot : (b - a) / (1 + c) * (1 + c) = b - a :=
    div_mul_cancel₀ _ (ne_of_gt hden)
  have hmatch : w - a = c * (b - w) := by
    dsimp only [w]
    nlinarith only [hquot]
  have hwb : w ≤ b := by
    have hq : 0 ≤ (b - a) / (1 + c) :=
      div_nonneg (sub_nonneg.mpr hab.le) hden.le
    dsimp only [w]
    linarith
  have haw : a ≤ w := by
    have hn : 0 ≤ c * (b - w) :=
      mul_nonneg hc.le (sub_nonneg.mpr hwb)
    linarith [hmatch]
  have hleft (x : ℝ) (hx : x ≤ w) : x - a ≤ c * (b - x) := by
    have hn : 0 ≤ c * (w - x) :=
      mul_nonneg hc.le (sub_nonneg.mpr hx)
    nlinarith [hmatch]
  have hright (x : ℝ) (hx : w < x) : c * (b - x) < x - a := by
    have hn : 0 ≤ c * (x - w) :=
      mul_nonneg hc.le (sub_nonneg.mpr hx.le)
    nlinarith [hmatch]
  obtain ⟨hL, hL₀, hLparts⟩ :=
    affine_parts_on_Ioc haw (1 : ℝ) (-a) f hf
  obtain ⟨hR, hR₀, hRparts⟩ :=
    affine_parts_on_Ioc hwb (-c) (c * b) f hf
  have hT :
      (∫ x in Set.Ioc a b, min (x - a) (c * (b - x)) • deriv f x) =
        (∫ x in Set.Ioc a w, ((1 : ℝ) * x + -a) • deriv f x) +
          (∫ x in Set.Ioc w b, ((-c) * x + c * b) • deriv f x) := by
    refine integral_Ioc_split haw hwb _ _ _ ?_ ?_ hL hR
    · intro x hx
      rw [min_eq_left (hleft x hx.2)]
      congr 1; ring
    · intro x hx
      rw [min_eq_right (hright x hx.1).le]
      congr 1; ring
  have hD :
      (∫ x in Set.Ioc a b,
        (if x - a ≤ c * (b - x) then (1 : ℝ) else -c) • f x) =
        (∫ x in Set.Ioc a w, (1 : ℝ) • f x) +
          (∫ x in Set.Ioc w b, (-c) • f x) := by
    refine integral_Ioc_split haw hwb _ _ _ ?_ ?_ hL₀ hR₀
    · intro x hx
      rw [ite_eq_left (hleft x hx.2)]
    · intro x hx
      rw [ite_eq_right (not_le.mpr (hright x hx.1))]
  have hboundary_a : (1 : ℝ) * a + -a = 0 := by ring
  have hboundary_b : (-c) * b + c * b = 0 := by ring
  have hboundary_w :
      (-c) * w + c * b = (1 : ℝ) * w + -a := by
    nlinarith [hmatch]
  have hfinal :
      (∫ x in Set.Ioc a b, min (x - a) (c * (b - x)) • deriv f x) =
        -(∫ x in Set.Ioc a b,
          (if x - a ≤ c * (b - x) then (1 : ℝ) else -c) • f x) := by
    rw [hT, hD, hLparts, hRparts,
      hboundary_a, hboundary_b, hboundary_w]
    simp only [zero_smul, sub_zero, zero_sub]
    abel
  simpa only [c, integral_Ioc_eq_integral_Ioo] using hfinal

end Packing
