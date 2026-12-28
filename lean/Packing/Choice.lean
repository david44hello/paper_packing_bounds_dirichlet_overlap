-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Packing.Core

@[expose] public noncomputable section
open MeasureTheory Filter Topology
namespace Packing

private lemma parameter_scale (C ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 32 ∧
      C * Real.sqrt δ ≤ ε ∧
      C * δ * (4 - Real.log δ) ^ 2 ≤ ε := by
  have hExp :
      Tendsto (fun x : ℝ => Real.exp (-x)) atTop (𝓝 0) := by
    simpa only [pow_zero, one_mul] using
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0)
  have hOne :
      Tendsto (fun x : ℝ => x * Real.exp (-x)) atTop (𝓝 0) := by
    simpa only [pow_one] using
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1)
  have hTwo :
      Tendsto (fun x : ℝ => x ^ 2 * Real.exp (-x)) atTop (𝓝 0) :=
    Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2
  have hPoly :
      Tendsto (fun x : ℝ => Real.exp (-x) * (4 + x) ^ 2)
        atTop (𝓝 0) := by
    have heq :
        (fun x : ℝ => Real.exp (-x) * (4 + x) ^ 2) =
          (fun x : ℝ => x ^ 2 * Real.exp (-x) +
            (8 * (x * Real.exp (-x)) + 16 * Real.exp (-x))) := by
      funext x
      ring
    rw [heq]
    simpa only [mul_zero, zero_add] using
      hTwo.add ((hOne.const_mul 8).add (hExp.const_mul 16))
  have hRoot :
      Tendsto (fun x : ℝ => C * Real.sqrt (Real.exp (-x)))
        atTop (𝓝 0) := by
    simpa using
      (((Real.continuous_sqrt.tendsto (0 : ℝ)).comp hExp).const_mul C)
  have hRate :
      Tendsto (fun x : ℝ => C * Real.exp (-x) * (4 + x) ^ 2)
        atTop (𝓝 0) := by
    simpa only [mul_zero, mul_assoc] using hPoly.const_mul C
  have heventδ :
      ∀ᶠ x : ℝ in atTop, Real.exp (-x) < 1 / 32 :=
    hExp.eventually (Iio_mem_nhds (by norm_num))
  have heventRoot :
      ∀ᶠ x : ℝ in atTop, C * Real.sqrt (Real.exp (-x)) < ε :=
    hRoot.eventually (Iio_mem_nhds hε)
  have heventRate :
      ∀ᶠ x : ℝ in atTop, C * Real.exp (-x) * (4 + x) ^ 2 < ε :=
    hRate.eventually (Iio_mem_nhds hε)
  rcases (heventδ.and (heventRoot.and heventRate)).exists with
    ⟨x, hxδ, hxRoot, hxRate⟩
  refine ⟨Real.exp (-x), Real.exp_pos _, hxδ, hxRoot.le, ?_⟩
  simpa only [Real.log_exp, sub_neg_eq_add] using hxRate.le

private lemma parameter_log_bound (δ A L : ℝ) (p : ℕ)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hA : 1 ≤ A) (hL : 1 ≤ L)
    (hlogA : Real.log A ≤ L) (hp : p ≤ 2) :
    0 ≤ Real.log (Real.exp 1 / (δ * (A * L ^ p)⁻¹)) ∧
      Real.log (Real.exp 1 / (δ * (A * L ^ p)⁻¹)) ≤
        (4 - Real.log δ) * L := by
  have hApos : 0 < A := by linarith
  have hLpos : 0 < L := by linarith
  have hden : 0 < A * L ^ p := mul_pos hApos (pow_pos hLpos _)
  have ht : 0 < δ * (A * L ^ p)⁻¹ :=
    mul_pos hδ (inv_pos.mpr hden)
  have hlogeq :
      Real.log (Real.exp 1 / (δ * (A * L ^ p)⁻¹)) =
        1 - Real.log δ + Real.log A + (p : ℝ) * Real.log L := by
    rw [Real.log_div (ne_of_gt (Real.exp_pos 1)) (ne_of_gt ht),
      Real.log_exp,
      Real.log_mul (ne_of_gt hδ) (inv_ne_zero (ne_of_gt hden)),
      Real.log_inv,
      Real.log_mul (ne_of_gt hApos) (pow_ne_zero _ (ne_of_gt hLpos)),
      Real.log_pow]
    ring
  have hlogδ : Real.log δ ≤ 0 := Real.log_nonpos hδ.le hδ1
  have hlogA0 : 0 ≤ Real.log A := Real.log_nonneg hA
  have hlogL0 : 0 ≤ Real.log L := Real.log_nonneg hL
  have hlogLle : Real.log L ≤ L := by
    linarith [Real.log_le_sub_one_of_pos hLpos]
  have hpcast : (p : ℝ) ≤ 2 := by exact_mod_cast hp
  have hpLog0 : 0 ≤ (p : ℝ) * Real.log L :=
    mul_nonneg (by positivity) hlogL0
  have hpLog : (p : ℝ) * Real.log L ≤ 2 * L := by
    calc
      (p : ℝ) * Real.log L ≤ 2 * Real.log L :=
        mul_le_mul_of_nonneg_right hpcast hlogL0
      _ ≤ 2 * L := by linarith
  have hbase : 1 - Real.log δ ≤ (1 - Real.log δ) * L := by
    have hnonneg : 0 ≤ 1 - Real.log δ := by linarith
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left hL hnonneg
  rw [hlogeq]
  constructor
  · linarith
  · nlinarith

private lemma logarithmic_parameter_rates (d : ℕ) (hd : d ≠ 2)
    (δ M : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hM : 0 ≤ M) :
    psi d (δ * gain d M) * M ≤ δ * (4 - Real.log δ) ^ 2 ∧
      chordRate d (δ * chordGain d M) * M ≤
        δ * (4 - Real.log δ) ^ 2 := by
  let A : ℝ := 1 + M
  let L : ℝ := Real.log (Real.exp 1 + M)
  let B : ℝ := 4 - Real.log δ
  let t₁ : ℝ := δ * (A * L)⁻¹
  let t₂ : ℝ := δ * (A * L ^ 2)⁻¹
  have hA : 1 ≤ A := by
    dsimp only [A]
    linarith
  have hApos : 0 < A := by linarith
  have hL : 1 ≤ L := by
    change 1 ≤ Real.log (Real.exp 1 + M)
    calc
      (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (Real.exp 1 + M) :=
        Real.log_le_log (Real.exp_pos 1) (by linarith)
  have hLpos : 0 < L := by linarith
  have he : (1 : ℝ) ≤ Real.exp 1 := by
    simpa only [Real.exp_zero] using
      (Real.exp_le_exp.mpr (show (0 : ℝ) ≤ 1 by norm_num))
  have hlogA : Real.log A ≤ L := by
    change Real.log A ≤ Real.log (Real.exp 1 + M)
    apply Real.log_le_log hApos
    dsimp only [A]
    linarith
  have hlogδ : Real.log δ ≤ 0 := Real.log_nonpos hδ.le hδ1
  have hB : 1 ≤ B := by
    dsimp only [B]
    linarith
  have hB0 : 0 ≤ B := by linarith
  have hBsq : B ≤ B ^ 2 := by
    nlinarith [sq_nonneg (B - 1)]
  have ht₁ : 0 ≤ t₁ := by
    dsimp only [t₁]
    positivity
  have ht₂ : 0 ≤ t₂ := by
    dsimp only [t₂]
    positivity
  have hratio : M / A ≤ 1 := by
    apply (div_le_iff₀ hApos).2
    dsimp only [A]
    linarith
  have hlog₁ :
      0 ≤ Real.log (Real.exp 1 / t₁) ∧
        Real.log (Real.exp 1 / t₁) ≤ B * L := by
    simpa only [t₁, B, pow_one] using
      parameter_log_bound δ A L 1 hδ hδ1 hA hL hlogA (by norm_num)
  have hlog₂ :
      0 ≤ Real.log (Real.exp 1 / t₂) ∧
        Real.log (Real.exp 1 / t₂) ≤ B * L := by
    simpa only [t₂, B] using
      parameter_log_bound δ A L 2 hδ hδ1 hA hL hlogA (by norm_num)
  have hpsi :
      t₁ * Real.log (Real.exp 1 / t₁) * M ≤ δ * B ^ 2 := by
    calc
      t₁ * Real.log (Real.exp 1 / t₁) * M ≤ t₁ * (B * L) * M :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hlog₁.2 ht₁) hM
      _ = δ * B * (M / A) := by
        dsimp only [t₁]
        field_simp [ne_of_gt hApos, ne_of_gt hLpos]
      _ ≤ δ * B * 1 :=
        mul_le_mul_of_nonneg_left hratio (mul_nonneg hδ.le hB0)
      _ ≤ δ * B ^ 2 := by
        simpa only [mul_one] using
          mul_le_mul_of_nonneg_left hBsq hδ.le
  have hsquare :
      Real.log (Real.exp 1 / t₂) ^ 2 ≤ (B * L) ^ 2 := by
    have hsum : 0 ≤ B * L + Real.log (Real.exp 1 / t₂) :=
      add_nonneg (mul_nonneg hB0 hLpos.le) hlog₂.1
    have hprod :=
      mul_nonneg (sub_nonneg.mpr hlog₂.2) hsum
    nlinarith only [hprod]
  have hchord :
      t₂ * Real.log (Real.exp 1 / t₂) ^ 2 * M ≤ δ * B ^ 2 := by
    calc
      t₂ * Real.log (Real.exp 1 / t₂) ^ 2 * M ≤
          t₂ * (B * L) ^ 2 * M :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hsquare ht₂) hM
      _ = δ * B ^ 2 * (M / A) := by
        dsimp only [t₂]
        field_simp [ne_of_gt hApos, ne_of_gt hLpos]
      _ ≤ δ * B ^ 2 * 1 :=
        mul_le_mul_of_nonneg_left hratio (by positivity)
      _ = δ * B ^ 2 := mul_one _
  constructor
  · simpa only [psi, gain, ite_eq_right hd, t₁, A, L, B] using hpsi
  · simpa only [chordRate, chordGain, ite_eq_right hd, t₂, A, L, B] using hchord

private lemma quadratic_parameter_rate (δ M : ℝ)
    (hδ : 0 < δ) (hM : 0 ≤ M) :
    Real.sqrt (δ * ((1 + M) ^ 2)⁻¹) * M ≤ Real.sqrt δ := by
  have hA : 0 < 1 + M := by linarith
  have hratio : M / (1 + M) ≤ 1 := by
    apply (div_le_iff₀ hA).2
    linarith
  rw [Real.sqrt_mul hδ.le, Real.sqrt_inv, Real.sqrt_sq hA.le]
  calc
    Real.sqrt δ * (1 + M)⁻¹ * M =
        Real.sqrt δ * (M / (1 + M)) := by
      rw [div_eq_mul_inv]
      ring
    _ ≤ Real.sqrt δ * 1 :=
      mul_le_mul_of_nonneg_left hratio (Real.sqrt_nonneg δ)
    _ = Real.sqrt δ := mul_one _

theorem small_parameter (d : ℕ) (C ε : ℝ) (hC : 0 < C) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1/32 ∧ ∀ M : ℝ, 0 ≤ M →
      C * psi d (δ * gain d M) * M ≤ ε ∧
      C * chordRate d (δ * chordGain d M) * M ≤ ε := by
  obtain ⟨δ, hδ, hδ32, hroot, hlog⟩ := parameter_scale C ε hε
  refine ⟨δ, hδ, hδ32, ?_⟩
  intro M hM
  by_cases hd : d = 2
  · have hrate := quadratic_parameter_rate δ M hδ hM
    have hbound :
        C * Real.sqrt (δ * ((1 + M) ^ 2)⁻¹) * M ≤ ε := by
      calc
        C * Real.sqrt (δ * ((1 + M) ^ 2)⁻¹) * M =
            C * (Real.sqrt (δ * ((1 + M) ^ 2)⁻¹) * M) :=
          mul_assoc _ _ _
        _ ≤ C * Real.sqrt δ :=
          mul_le_mul_of_nonneg_left hrate hC.le
        _ ≤ ε := hroot
    constructor
    · simpa only [psi, gain, ite_eq_left hd] using hbound
    · simpa only [chordRate, chordGain, ite_eq_left hd] using hbound
  · have hδ1 : δ ≤ 1 := by linarith
    obtain ⟨hpsi, hchord⟩ :=
      logarithmic_parameter_rates d hd δ M hδ hδ1 hM
    constructor
    · calc
        C * psi d (δ * gain d M) * M =
            C * (psi d (δ * gain d M) * M) :=
          mul_assoc _ _ _
        _ ≤ C * (δ * (4 - Real.log δ) ^ 2) :=
          mul_le_mul_of_nonneg_left hpsi hC.le
        _ ≤ ε := by
          simpa only [mul_assoc] using hlog
    · calc
        C * chordRate d (δ * chordGain d M) * M =
            C * (chordRate d (δ * chordGain d M) * M) :=
          mul_assoc _ _ _
        _ ≤ C * (δ * (4 - Real.log δ) ^ 2) :=
          mul_le_mul_of_nonneg_left hchord hC.le
        _ ≤ ε := by
          simpa only [mul_assoc] using hlog

end Packing
