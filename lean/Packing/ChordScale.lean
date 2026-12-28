-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Packing.Core

@[expose] public noncomputable section
open MeasureTheory Filter Topology
open MeasureTheory.Measure
open scoped Pointwise
namespace Packing

private theorem smul_mem_dilate_iff {d : ℕ} {k : ℝ} (hk : k ≠ 0)
    {U : Set (X d)} {x : X d} :
    k • x ∈ dilate k U ↔ x ∈ U := by
  change (∃ y ∈ U, k • y = k • x) ↔ x ∈ U
  constructor
  · rintro ⟨y, hy, h⟩
    have hyx : y = x := by
      simpa only [smul_smul, inv_mul_cancel₀ hk, one_smul] using
        congrArg (fun z : X d => k⁻¹ • z) h
    simpa only [hyx] using hy
  · intro hx
    exact ⟨x, hx, rfl⟩

private theorem lineSection_dilate {d : ℕ} {k : ℝ} (hk : k ≠ 0)
    (U : Set (X d)) (e x : X d) :
    {t : ℝ | k • x + t • e ∈ dilate k U} =
      (fun s : ℝ => k * s) '' {s : ℝ | x + s • e ∈ U} := by
  ext t
  change (k • x + t • e ∈ dilate k U) ↔
    ∃ s : ℝ, x + s • e ∈ U ∧ k * s = t
  constructor
  · intro ht
    refine ⟨k⁻¹ * t, ?_, ?_⟩
    · apply (smul_mem_dilate_iff hk).mp
      have hs :
          k • (x + (k⁻¹ * t) • e) = k • x + t • e := by
        rw [smul_add, smul_smul, ← mul_assoc, mul_inv_cancel₀ hk, one_mul]
      rw [hs]
      exact ht
    · simp only [← mul_assoc, mul_inv_cancel₀ hk, one_mul]
  · rintro ⟨s, hs, rfl⟩
    rw [← smul_smul, ← smul_add]
    exact (smul_mem_dilate_iff hk).mpr hs

private theorem connectedComponentIn_image_homeomorph
    {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (h : A ≃ₜ B) (S : Set A) (a : A) :
    connectedComponentIn (h '' S) (h a) =
      h '' connectedComponentIn S a := by
  by_cases ha : a ∈ S
  · exact (h.image_connectedComponentIn ha).symm
  · have hha : h a ∉ h '' S := by
      rintro ⟨b, hb, hba⟩
      exact ha ((h.injective hba) ▸ hb)
    simp only [connectedComponentIn_eq_empty hha,
        connectedComponentIn_eq_empty ha, Set.image_empty]

private theorem connectedComponentIn_mul_image {k : ℝ} (hk : k ≠ 0)
    (S : Set ℝ) :
    connectedComponentIn ((fun s : ℝ => k * s) '' S) 0 =
      (fun s : ℝ => k * s) '' connectedComponentIn S 0 := by
  let h : ℝ ≃ₜ ℝ :=
    { toFun := fun s => k * s
      invFun := fun s => k⁻¹ * s
      left_inv := by
        intro s
        simp only [← mul_assoc, inv_mul_cancel₀ hk, one_mul]
      right_inv := by
        intro s
        simp only [← mul_assoc, mul_inv_cancel₀ hk, one_mul]
      continuous_toFun := continuous_const.mul continuous_id
      continuous_invFun := continuous_const.mul continuous_id }
  have hh := connectedComponentIn_image_homeomorph h S 0
  change connectedComponentIn ((fun s : ℝ => k * s) '' S) (k * 0) =
    (fun s : ℝ => k * s) '' connectedComponentIn S 0 at hh
  simpa only [mul_zero] using hh

private theorem integral_smul_image
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [IsAddHaarMeasure (volume : Measure E)]
    {k : ℝ} (hk : 0 < k) (S : Set E) (f : E → ℝ) :
    (∫ x in (fun y : E => k • y) '' S, f x) =
      k ^ Module.finrank ℝ E * ∫ x in S, f (k • x) := by
  have h := setIntegral_comp_smul_of_pos (volume : Measure E) f S hk
  have hset : k • S = (fun y : E => k • y) '' S := by
    rfl
  have hpow : k ^ Module.finrank ℝ E ≠ 0 :=
    pow_ne_zero _ (ne_of_gt hk)
  have h' :
      (∫ x in S, f (k • x)) =
        (k ^ Module.finrank ℝ E)⁻¹ *
          ∫ x in (fun y : E => k • y) '' S, f x := by
    simpa only [hset, smul_eq_mul] using h
  calc
    (∫ x in (fun y : E => k • y) '' S, f x) =
        k ^ Module.finrank ℝ E *
          ((k ^ Module.finrank ℝ E)⁻¹ *
            ∫ x in (fun y : E => k • y) '' S, f x) := by
      rw [← mul_assoc, mul_inv_cancel₀ hpow, one_mul]
    _ = k ^ Module.finrank ℝ E * ∫ x in S, f (k • x) := by
      rw [← h']

private theorem volume_mul_image {k : ℝ} (hk : 0 < k) (S : Set ℝ) :
    (volume ((fun s : ℝ => k * s) '' S)).toReal =
      k * (volume S).toReal := by
  have h := integral_smul_image (E := ℝ) hk S (fun _ : ℝ => (1 : ℝ))
  simpa [Measure.real, smul_eq_mul] using h

private theorem chordLength_dilate_smul {d : ℕ} {k : ℝ} (hk : 0 < k)
    (U : Set (X d)) (e x : X d) :
    chordLength (dilate k U) e (k • x) = k * chordLength U e x := by
  unfold chordLength
  rw [lineSection_dilate (ne_of_gt hk) U e x,
    connectedComponentIn_mul_image (ne_of_gt hk), volume_mul_image hk]

theorem chord_dilate {d : ℕ} {U : Set (X d)} {e : X d} (_he : ‖e‖ = 1)
    {k : ℝ} (hk : 0 < k) : chord (dilate k U) e = k^(d+1) * chord U e := by
  have hdim : Module.finrank ℝ (X d) = d := by
    simp [X, HeatDomain.Space]
  calc
    chord (dilate k U) e =
        k ^ d * ∫ x in U, chordLength (dilate k U) e (k • x) := by
      simpa only [chord, dilate, hdim] using
        (integral_smul_image hk U (chordLength (dilate k U) e))
    _ = k ^ d * (k * chord U e) := by
      simp_rw [chordLength_dilate_smul hk]
      rw [integral_const_mul]
      rfl
    _ = k ^ (d + 1) * chord U e := by
      rw [pow_succ, mul_assoc]

end Packing
