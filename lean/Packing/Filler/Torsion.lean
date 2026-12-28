-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - A test function characterization of the torsional rigidity on bounded open sets.
module
public import Packing.Core
public import Packing.Filler.Cover

@[expose] public noncomputable section
open MeasureTheory Set
namespace Packing.Filler

open HeatDomain (testFunctions energy)

namespace Variational

variable {d n : ℕ} {F : Set (X d)} {u : X d → ℝ} {A : ℝ}

def gradientSq (u : X d → ℝ) (x : X d) : ℝ :=
  ∑ i : Fin d, (fderiv ℝ u x (EuclideanSpace.single i 1)) ^ 2

def functional (u : X d → ℝ) := 2 * (∫ x, u x) - energy u

theorem deriv_continuous (hu : u ∈ testFunctions F) (v : X d) :
    Continuous (fun x => fderiv ℝ u x v) :=
  (hu.1.continuous_fderiv (by simp)).clm_apply continuous_const

theorem gradient_integrable (hu : u ∈ testFunctions F) : Integrable (gradientSq u) := by
  apply integrable_finsetSum
  intro i _
  let v : X d := EuclideanSpace.single i 1
  have hc := deriv_continuous hu v
  have hs := hu.2.1.fderiv_apply ℝ v
  simp only [sq]
  exact (hc.mul hc).integrable_of_hasCompactSupport (hs.mul_left)

theorem scale (hu : u ∈ testFunctions F) (a : ℝ) :
    functional (a • u) = 2 * (a * ∫ x, u x) - a ^ 2 * energy u := by
  have hd (x) := (hu.1.differentiable (by simp)) x
  unfold functional energy
  rw [← integral_const_mul a, ← integral_const_mul (a ^ 2)]
  have ha (x v : X d) : (a • fderiv ℝ u x) v = a * fderiv ℝ u x v := rfl
  simp only [fderiv_const_smul (hd _) a, ha, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]

private theorem functional_bounded (hd : 1 ≤ d) (ho : IsOpen F) (hb : Bornology.IsBounded F) :
    ∃ B : ℝ, ∀ u ∈ testFunctions F, functional u ≤ B := by
  let i : Fin d := ⟨0, hd⟩
  let v : X d := EuclideanSpace.single i 1
  let p : X d →L[ℝ] ℝ := EuclideanSpace.proj i
  have hv : p v = 1 := by simp [v, p]
  let g := F.indicator (fun x => (p x) ^ 2)
  have hg : Integrable g :=
    ((p.continuous.pow 2).continuousOn.integrableOn_compact hb.isCompact_closure
      ).mono_set subset_closure |>.integrable_indicator ho.measurableSet
  refine ⟨∫ x, g x, ?_⟩
  intro u hu
  have hdv := deriv_continuous hu v
  have hgv := hu.2.1.fderiv_apply ℝ v
  have h1 : Integrable (fun x => p x * fderiv ℝ u x v) :=
    (p.continuous.mul hdv).integrable_of_hasCompactSupport hgv.mul_left
  have h2 : Integrable (fun x => p x * u x) :=
    (p.continuous.mul hu.1.continuous).integrable_of_hasCompactSupport hu.2.1.mul_left
  have hu' : Integrable u := hu.1.continuous.integrable_of_hasCompactSupport hu.2.1
  have h3 : Integrable (fun x => fderiv ℝ p x v * u x) := by simpa [hv] using hu'
  have he := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable h3 h1 h2
    (fun _ _ => p.differentiableAt) (fun _ _ => hu.1.differentiable (by simp) _)
  simp only [ContinuousLinearMap.fderiv, hv, one_mul] at he
  have hi : (∫ x, (-2) * (p x * fderiv ℝ u x v) - gradientSq u x) ≤ ∫ x, g x := by
    apply integral_mono ((h1.const_mul _).sub (gradient_integrable hu)) hg
    intro x
    change (-2) * (p x * fderiv ℝ u x v) - gradientSq u x ≤ g x
    have hj : (fderiv ℝ u x v) ^ 2 ≤ gradientSq u x :=
      Finset.single_le_sum (f := fun j : Fin d => (fderiv ℝ u x (EuclideanSpace.single j 1)) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    by_cases hx : x ∈ F
    · rw [show g x = (p x) ^ 2 from indicator_of_mem hx _]
      nlinarith [sq_nonneg (p x + fderiv ℝ u x v)]
    · have hz := fderiv_of_notMem_tsupport ℝ (show x ∉ tsupport u from fun h => hx (hu.2.2 h))
      simp [hz, gradientSq, g, hx]
  rw [integral_sub (h1.const_mul _) (gradient_integrable hu), integral_const_mul, he] at hi
  unfold functional
  change (-2) * (-(∫ x, u x)) - energy u ≤ ∫ x, g x at hi
  linarith

theorem scaled_ratio (hu : u ∈ testFunctions F) :
    functional (((∫ x, u x) / energy u) • u) = (∫ x, u x) ^ 2 / energy u := by
  rw [scale hu]
  by_cases h : energy u = 0
  · simp [h]
  field_simp
  ring

theorem functional_le (hd : 1 ≤ d) (ho : IsOpen F) (hb : Bornology.IsBounded F)
    (hu : u ∈ testFunctions F) : functional u ≤ torsion F := by
  obtain ⟨B, hB⟩ := functional_bounded hd ho hb
  have ht : (∫ x, u x) ^ 2 / energy u ≤ torsion F := by
    refine le_csSup ?_ ⟨u, hu, rfl⟩
    refine ⟨B, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    change (∫ x, w x) ^ 2 / energy w ≤ B
    rw [← scaled_ratio hw]
    exact hB _ ((testFunctions F).smul_mem _ hw)
  refine le_trans ?_ ht
  have hn : 0 ≤ energy u := integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  rcases hn.eq_or_lt with h | h
  · have hzero : (∫ x, u x) = 0 := by
      by_contra hne
      have he := hB _ ((testFunctions F).smul_mem ((B + 1) / 2 / (∫ x, u x)) hu)
      rw [scale hu, div_mul_cancel₀ _ hne, ← h] at he
      linarith
    simp [functional, hzero, ← h]
  · rw [le_div_iff₀ h, functional]
    nlinarith [sq_nonneg ((∫ x, u x) - energy u)]

theorem approximate (F : Set (X d)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ u ∈ testFunctions F, torsion F - δ ≤ functional u := by
  have hx : torsion F - δ < torsion F := by linarith
  unfold torsion at hx
  have hne : ((fun v : X d → ℝ => (∫ x, v x) ^ 2 / energy v) ''
      (testFunctions F : Set (X d → ℝ))).Nonempty := ⟨_, 0, (testFunctions F).zero_mem, rfl⟩
  obtain ⟨_, ⟨u, hu, rfl⟩, hh⟩ := exists_lt_of_lt_csSup hne hx
  exact ⟨_, (testFunctions F).smul_mem _ hu, le_trans hh.le (scaled_ratio hu).symm.le⟩

variable {U : Fin n → Set (X d)} {w : Fin n → X d → ℝ}

theorem energy_sum (hw : ∀ i, w i ∈ testFunctions (U i)) (hm : Multiplicity U A) :
    energy (∑ i, w i) ≤ A * ∑ i, energy (w i) := by
  have hd (x : X d) (i : Fin n) := (hw i).1.differentiable (by simp) x
  have hsum : Integrable (gradientSq (∑ i, w i)) := by
    apply gradient_integrable (F := univ)
    exact Submodule.sum_mem _ fun i _ => ⟨(hw i).1, (hw i).2.1, subset_univ _⟩
  change (∫ x, gradientSq (∑ i, w i) x) ≤ A * ∑ i, ∫ x, gradientSq (w i) x
  rw [← integral_finsetSum _ (fun i _ => gradient_integrable (hw i)), ← integral_const_mul]
  apply integral_mono hsum ((integrable_finsetSum _ fun i _ => gradient_integrable (hw i)).const_mul A)
  intro x
  simp [gradientSq, fderiv_sum (fun i _ => hd x i)]
  rw [Finset.sum_comm (s := Finset.univ (α := Fin n)), Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  let f := fun i => (U i).indicator (fun _ => (1 : ℝ)) x
  let g := fun i => fderiv ℝ (w i) x (EuclideanSpace.single k 1)
  have hfg (i) : f i * g i = g i := by
    by_cases hx : x ∈ U i
    · simp [f, hx]
    · have hh : x ∉ tsupport (w i) := fun h => hx ((hw i).2.2 h)
      simp [g, fderiv_of_notMem_tsupport ℝ hh]
  have hff (i) : f i ^ 2 = f i := by by_cases hx : x ∈ U i <;> simp [f, hx]
  have hs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g
  simp_rw [hfg, hff] at hs
  exact hs.trans (mul_le_mul_of_nonneg_right (hm x) (Finset.sum_nonneg fun _ _ => sq_nonneg _))

theorem sum_functional (hd : 1 ≤ d) (ho : IsOpen F) (hb : Bornology.IsBounded F)
    (hs : ∀ i, U i ⊆ F) (hw : ∀ i, w i ∈ testFunctions (U i))
    (hm : Multiplicity U A) (ha : 0 < A) :
    (∑ i, functional (w i)) ≤ A * torsion F := by
  have hw' : ∑ i, w i ∈ testFunctions F := Submodule.sum_mem _ fun i _ =>
    ⟨(hw i).1, (hw i).2.1, (hw i).2.2.trans (hs i)⟩
  have hint (i : Fin n) : Integrable (w i) :=
    (hw i).1.continuous.integrable_of_hasCompactSupport (hw i).2.1
  have hint' : (∫ x, (∑ i, w i) x) = ∑ i, ∫ x, w i x := by
    simp only [Finset.sum_apply]
    exact integral_finsetSum _ (fun i _ => hint i)
  have hh := functional_le hd ho hb ((testFunctions F).smul_mem A⁻¹ hw')
  rw [scale hw', hint'] at hh
  unfold functional
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  field_simp at hh
  apply le_of_mul_le_mul_left _ ha
  linarith only [hh, energy_sum hw hm]

theorem sum_torsion (hd : 1 ≤ d) (ho : IsOpen F) (hb : Bornology.IsBounded F)
    (hs : ∀ i, U i ⊆ F) (hm : Multiplicity U A) (ha : 0 < A) :
    (∑ i, torsion (U i)) ≤ A * torsion F := by
  apply le_of_forall_pos_le_add
  intro ε hε
  let δ := ε / ((n : ℝ) + 1)
  have hδ : 0 < δ := by unfold δ; positivity
  choose w hw h using fun i => approximate (U i) hδ
  have hi := (Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)).trans
    (sum_functional hd ho hb hs hw hm ha)
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hi
  have he : ((n : ℝ) + 1) * δ = ε := mul_div_cancel₀ _ (by positivity)
  linarith

end Variational

end Packing.Filler
