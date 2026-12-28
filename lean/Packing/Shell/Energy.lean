-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - The Fourier shell estimates for nested domains in Section 2.
module
public import Packing.Core

@[expose] public noncomputable section
open MeasureTheory Set Module
open scoped InnerProductSpace
namespace Packing.Shell
variable {d : ℕ} {t : ℝ}

/-- Shell of Lemma 2.2 in angular frequency coordinates. -/
def band (d : ℕ) (t : ℝ) : Set (X d) :=
  {q | 1 - 5*t ≤ ‖q‖^2 ∧ ‖q‖^2 ≤ 1 + 8*t}

def weight (t : ℝ) (q : X d) : ℝ := 1 + |‖q‖^2 - 1| / t

def ramp (t : ℝ) (q : X d) : ℝ := max (1 - t - ‖q‖^2) 0

theorem band_closed : IsClosed (band d t) := by
  change IsClosed ({q : X d | 1 - 5*t ≤ ‖q‖^2} ∩ {q | ‖q‖^2 ≤ 1 + 8*t})
  exact (isClosed_le continuous_const (by fun_prop)).inter
    (isClosed_le (by fun_prop) continuous_const)

theorem band_measurable : MeasurableSet (band d t) := band_closed.measurableSet

theorem weight_pos (ht : 0 < t) (q : X d) : 0 < weight t q := by
  unfold weight
  positivity

variable {f : X d → ℝ}

theorem ramp_integrable (ht : 0 < t) (hf : Integrable f) :
    Integrable (fun q => ramp t q * f q) := by
  refine hf.bdd_mul (by unfold ramp; fun_prop) (c := 1) (Filter.Eventually.of_forall fun q => ?_)
  rw [Real.norm_of_nonneg (show 0 ≤ ramp t q from le_max_right _ _)]
  exact max_le (by nlinarith [sq_nonneg ‖q‖]) zero_le_one

/-- A simultaneous pair of pointwise majorants for both tails and the weight.
The coefficients on the low and high tails are respectively 1/4 and 1/8. -/
private theorem tail_majorant (ht : 0 < t) (q : X d) :
    8*t ≤ 8*t * (band d t).indicator (fun _ => (1:ℝ)) q +
      3*ramp t q + t + ‖q‖^2 - 1 ∧
    t * weight t q ≤ 2*ramp t q + 3*t + ‖q‖^2 - 1 := by
  have h₁ : 1 - t - ‖q‖^2 ≤ ramp t q := le_max_left _ _
  have h₂ : 0 ≤ ramp t q := le_max_right _ _
  constructor
  · by_cases hq : q ∈ band d t
    · rw [indicator_of_mem hq]; linarith
    rw [indicator_of_notMem hq]
    change ¬ (1 - 5*t ≤ ‖q‖^2 ∧ ‖q‖^2 ≤ 1 + 8*t) at hq
    by_cases h : 1 - 5*t ≤ ‖q‖^2
    · have := not_le.mp (fun hh => hq ⟨h,hh⟩); linarith
    linarith
  · rw [weight, mul_add, mul_div_cancel₀ _ ht.ne']
    cases le_total (‖q‖^2 - 1) 0 with
    | inl h => rw [abs_of_nonpos h]; linarith
    | inr h => rw [abs_of_nonneg h]; linarith

/-- The two shell conclusions from the Rayleigh and leakage bounds, for an
arbitrary integrable power density. No normalization or nonzero condition. -/
theorem energy_shell (ht : 0 < t) (hf : Integrable f) (hp : ∀ q, 0 ≤ f q)
    (he : Integrable (fun q => ‖q‖^2 * f q))
    (hr : (∫ q, ‖q‖^2 * f q) ≤ ∫ q, f q)
    (hl : (∫ q, ramp t q * f q) ≤ t * ∫ q, f q) :
    (∫ q, f q) / 2 ≤ (∫ q in band d t, f q) ∧
    (∫ q, weight t q * f q) ≤ 5 * ∫ q, f q := by
  have hb := hf.indicator (band_measurable (t := t))
  have ha := ramp_integrable ht hf
  have hw : Integrable (fun q => weight t q * f q) := by
    have he' := ((he.sub hf).abs).div_const t
    convert hf.add he' using 1
    ext q
    simp only [weight, Pi.add_apply, Pi.sub_apply]
    rw [add_mul, one_mul, div_mul_eq_mul_div, ← sub_one_mul, abs_mul, abs_of_nonneg (hp q)]
  constructor
  · have h := integral_mono (hf.const_mul (8*t))
        (((((hb.const_mul (8*t)).add (ha.const_mul 3)).add (hf.const_mul t)).add he).sub hf)
        (fun q => by
          simp only [Pi.add_apply, Pi.sub_apply]
          have H := mul_le_mul_of_nonneg_right (tail_majorant ht q).1 (hp q)
          by_cases hq : q ∈ band d t
          · simp only [indicator_of_mem hq] at H ⊢; linarith
          simp only [indicator_of_notMem hq] at H ⊢; linarith)
    have h₁ := (hb.const_mul (8*t)).add (ha.const_mul 3)
    have h₂ := h₁.add (hf.const_mul t)
    rw [integral_sub' (h₂.add he) hf, integral_add' h₂ he,
      integral_add' h₁ (hf.const_mul _), integral_add' (hb.const_mul _) (ha.const_mul _),
      integral_const_mul, integral_const_mul, integral_indicator band_measurable,
      integral_const_mul, integral_const_mul] at h
    apply le_of_mul_le_mul_left _ ht
    linarith
  · have h := integral_mono (hw.const_mul t)
        ((((ha.const_mul 2).add (hf.const_mul (3*t))).add he).sub hf)
        (fun q => by
          simp only [Pi.add_apply, Pi.sub_apply]
          linarith [mul_le_mul_of_nonneg_right (tail_majorant ht q).2 (hp q)])
    have h₁ := (ha.const_mul 2).add (hf.const_mul (3*t))
    rw [integral_sub' (h₁.add he) hf, integral_add' h₁ he,
      integral_add' (ha.const_mul _) (hf.const_mul _), integral_const_mul, integral_const_mul,
      integral_const_mul] at h
    apply le_of_mul_le_mul_left _ ht
    linarith

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

/-- Remove a maximal orthonormal family of bad vectors. This does not need
the spectral theorem or even that the leakage is a quadratic form. -/
theorem discard {D : ℝ} (ht : 0 < t) (leak : V → ℝ)
    (htrace : ∀ {n : ℕ} (v : Fin n → V), Orthonormal ℂ v → ∑ i, leak (v i) ≤ D) :
    ∃ W : Submodule ℂ V, (finrank ℂ V : ℝ) ≤ D / t + finrank ℂ W ∧
      ∀ v ∈ W, ‖v‖ = 1 → leak v ≤ t := by
  classical
  let bad : Set ℕ := {n | ∃ v : Fin n → V, Orthonormal ℂ v ∧ ∀ i, t < leak (v i)}
  have hne : bad.Nonempty := ⟨0, Fin.elim0, Orthonormal.of_isEmpty _, fun i => i.elim0⟩
  have hfin : bad.Finite := by
    apply (finite_Iic (finrank ℂ V)).subset
    rintro n ⟨v, hv, _⟩
    simpa using hv.linearIndependent.fintype_card_le_finrank
  obtain ⟨v, hv, hbad⟩ := hne.csSup_mem hfin
  let A := Submodule.span ℂ (range v)
  refine ⟨Aᗮ, ?_, ?_⟩
  · have hdim : finrank ℂ A = sSup bad := by
      simp [A, finrank_span_eq_card hv.linearIndependent]
    have hsum := (Finset.sum_le_sum (s := Finset.univ)
      (fun i _ => (hbad i).le)).trans (htrace v hv)
    have hcard : (finrank ℂ A : ℝ) ≤ D / t := by
      rw [hdim, le_div_iff₀ ht]
      simpa using hsum
    rw [← A.finrank_add_finrank_orthogonal, Nat.cast_add]
    exact add_le_add_left hcard _
  · intro w hw hw1
    by_contra! h
    have hnext : sSup bad + 1 ∈ bad := by
      refine ⟨Matrix.vecCons w v, orthonormal_vecCons_iff.mpr ⟨hw1, ?_, hv⟩, ?_⟩
      · intro i
        exact inner_eq_zero_symm.mp ((Submodule.mem_orthogonal A w).mp hw _ <|
          Submodule.subset_span (mem_range_self i))
      · simpa [Fin.forall_fin_succ] using And.intro h hbad
    exact (Nat.not_succ_le_self _) (le_csSup hfin.bddAbove hnext)

end Packing.Shell
