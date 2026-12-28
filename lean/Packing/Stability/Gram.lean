-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Section 3. From multiplier factorizations to finite Fourier compressions.
module
public import Packing.Stability.Blocks

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal Asymptotics
namespace Packing.Stability
open Classical
variable {d : ℕ} {F S : Set (X d)} {M : ℝ} {U : X d → ℝ}

namespace Fourier
open Diagonal
variable {R l b δ : ℝ} {n : ℕ} {κ : Cutoffs} {f : X d → ℝ}
  {T : Finset (Lattice d)}

def embed (T : Finset (Lattice d)) : (Lattice d → ℂ) →ₗ[ℂ] Modes d where
  toFun x := Finsupp.indicator T fun i _ => x i
  map_add' x y := by
    ext i
    simp only [Finsupp.indicator_apply,add_apply]
    split <;> simp
  map_smul' c x := by
    ext i
    simp only [Finsupp.indicator_apply,smul_apply,RingHom.id_apply]
    split <;> simp

theorem embed_at (x : Lattice d → ℂ) {i : Lattice d} (hi : i ∈ T) :
    embed T x i = x i := Finsupp.indicator_of_mem hi _

theorem support_le (x : Lattice d → ℂ) : (embed T x).support ⊆ T :=
  Finsupp.support_indicator_subset T (fun i _ => x i)

theorem diagonal_form (D : Lattice d → ℝ) (x : Lattice d → ℂ) :
    (∑ i ∈ (embed T x).support, D i * ‖embed T x i‖^2) = form T D x := by
  unfold form
  refine (Finset.sum_subset (support_le x) ?_).trans (Finset.sum_congr rfl fun i hi => ?_)
  · intro i _ h
    have hz := Finsupp.notMem_support_iff.mp h
    simp [hz]
  · rw [embed_at x hi]

theorem select {V : Submodule ℂ (Modes d)} (hv : Module.Finite ℂ V)
    (h : ∀ x ∈ V, retained R b x) :
    ∃ T : Finset (Lattice d), (∀ x ∈ V, x.support ⊆ T) ∧
      (∀ i ∈ T, b ≤ deviation (wave R i)) := by
  obtain ⟨B,hB⟩ := Module.Finite.iff_fg.mp hv
  let T := B.biUnion (fun v : Modes d => v.support)
  have hm : V ≤ Finsupp.supported ℂ ℂ (T : Set (Lattice d)) := by
    rw [← hB]
    refine Submodule.span_le.mpr ?_
    intro v hv'
    exact fun i hi => Finset.mem_biUnion.mpr ⟨v,hv',hi⟩
  refine ⟨T,fun v hv' => fun _ hi => hm hv' hi,?_⟩
  intro i hi
  obtain ⟨v,hv',hvi⟩ := Finset.mem_biUnion.mp hi
  exact h v (hB ▸ Submodule.subset_span hv') i hvi

def positiveHalf (s : Fin n → Bool) (u : Output n) :=
  ∑ i, if s i then ‖u i‖^2 else 0

def negativeHalf (s : Fin n → Bool) (u : Output n) :=
  ∑ i, if s i then 0 else ‖u i‖^2

theorem halves (s : Fin n → Bool) (u : Output n) :
    positiveHalf s u + negativeHalf s u = ‖u‖^2 := by
  rw [positiveHalf, negativeHalf, ← Finset.sum_add_distrib, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  split <;> simp

theorem first_diagonal (s : Fin n → Bool) (u : Output n) :
    form Finset.univ (fun i => ((jSign ∘ s) i)⁻¹) (coord n u) =
      negativeHalf s u - positiveHalf s u := by
  rw [form, positiveHalf, negativeHalf, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (jSign (s i))⁻¹ * ‖u i‖^2 = _
  cases s i <;> norm_num [jSign]

theorem second_diagonal (s : Fin n → Bool) (u : Output n) :
    form Finset.univ (fun i => ((jModified ∘ s) i)⁻¹) (coord n u) =
      2 * negativeHalf s u - positiveHalf s u / 2 := by
  rw [form, positiveHalf, negativeHalf, Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (jModified (s i))⁻¹ * ‖u i‖^2 = _
  cases s i <;> norm_num [jModified]
  ring

/-- Factorization proved in Packing.GramFactor. The two squared norms are the Gram forms of
sqrt(l*g)*P and sqrt(U) on finite modes. The last inequality is their joint
operator bound from Parseval. Smoothing preserves the constant Fourier mode. -/
def Factors (d : ℕ) (κ : Cutoffs) : Prop :=
  ∀ M R l : ℝ, 0 < M → 0 < R → l ∈ Ioo (0 : ℝ) (1/8) →
  ∀ f U : X d → ℝ, Potential (cube d R) f 1 → Potential (cube d R) U M →
  average R (smoothField κ R f) = average R f ∧
  ∀ T : Finset (Lattice d), ∃ n : ℕ, ∃ s : Fin n → Bool, ∃ Z : Lattice d → Output n,
    ∀ x : Lattice d → ℂ,
      positiveHalf s (push T Z x) = l * perturbation κ R f (embed T x) ∧
      negativeHalf s (push T Z x) = potentialForm R U (embed T x) ∧
      ‖push T Z x‖^2 ≤ (l+M) * ∑ i ∈ T, ‖x i‖^2

theorem adjoint_bound (hM : 0 ≤ l + M) (Z : Lattice d → Output n)
    (h : ∀ x : Lattice d → ℂ, ‖push T Z x‖^2 ≤ (l+M) * ∑ i ∈ T, ‖x i‖^2)
    (u : Output n) : (∑ i ∈ T, ‖inner ℂ u (Z i)‖^2) ≤ (l+M) * ‖u‖^2 := by
  let x := fun i => inner ℂ (Z i) u
  let a := ∑ i ∈ T, ‖x i‖^2
  have he : inner ℂ (push T Z x) u = (a : ℂ) := by
    simp only [push,LinearMap.sum_apply,LinearMap.smulRight_apply,LinearMap.proj_apply,
      sum_inner,inner_smul_left,a,Complex.ofReal_sum,Complex.ofReal_pow]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact (RCLike.inner_apply' (x i) (x i)).symm.trans (inner_self_eq_norm_sq_to_K _)
  have h0 : 0 ≤ a := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hi := norm_inner_le_norm (𝕜 := ℂ) (push T Z x) u
  rw [he, Complex.norm_real, Real.norm_eq_abs,abs_of_nonneg h0] at hi
  have hl := pow_le_pow_left₀ h0 hi 2
  rw [mul_pow] at hl
  have hz := hl.trans (mul_le_mul_of_nonneg_right (h x) (sq_nonneg _))
  have heq : (∑ i ∈ T, ‖inner ℂ u (Z i)‖^2) = a :=
    Finset.sum_congr rfl fun i _ => by rw [norm_inner_symm]
  rw [heq]
  rcases h0.eq_or_lt with hh|hp
  · rw [← hh]
    exact mul_nonneg hM (sq_nonneg _)
  · apply le_of_mul_le_mul_left _ hp
    change a^2 ≤ (l+M) * a * ‖u‖^2 at hz
    linarith


theorem single_diagonal (p : X d → ℝ) (g : X d → ℝ) (R : ℝ) (i : Lattice d) :
    average R (fun x => g x * ‖poly R p (Finsupp.single i 1) x‖^2) =
      average R g * p (wave R i)^2 := by
  have he (x : X d) : ‖poly R p (Finsupp.single i 1) x‖^2 = p (wave R i)^2 := by
    simp [poly,Complex.norm_exp,Real.norm_eq_abs,sq_abs]
  simp_rw [he]
  rw [average,average,integral_mul_const]
  ring

theorem column_norm {s : Fin n → Bool} {Z : Lattice d → Output n}
    (he : average R (smoothField κ R f) = average R f)
    (h : ∀ x : Lattice d → ℂ,
      positiveHalf s (push T Z x) = l * perturbation κ R f (embed T x) ∧
      negativeHalf s (push T Z x) = potentialForm R U (embed T x) ∧
      ‖push T Z x‖^2 ≤ (l+M) * ∑ i ∈ T, ‖x i‖^2)
    (i : Lattice d) (hi : i ∈ T) :
    ‖Z i‖^2 = l * average R f * cutWeight κ R i + average R U := by
  let x := fun j : Lattice d => if j = i then (1:ℂ) else 0
  have hpush : push T Z x = Z i := by
    simp [push, LinearMap.sum_apply, x, hi, ite_smul]
  have hem : embed T x = Finsupp.single i 1 := by
    ext j
    by_cases hj : j = i
    · subst j
      simp [embed_at x hi, x]
    · have hz : embed T x j = 0 := by
        change Finsupp.indicator T (fun j _ => x j) j = 0
        simp [Finsupp.indicator_apply,x,hj]
      simp [hz,Ne.symm hj]
  have hz := halves s (push T Z x)
  rw [(h x).1, (h x).2.1, hpush, hem, perturbation,potentialForm,
    single_diagonal,single_diagonal,he] at hz
  unfold cutWeight
  simpa [mul_assoc] using hz.symm


theorem compression (h : Factors d κ) : Compressible d κ := by
  intro M R l b δ hM hr hl _ _ f U hf hu V hv hret
  obtain ⟨T,hT,hs⟩ := select hv.1 hret
  let I := T.filter (fun i => dispersion R i ≤ 4 * (M+1))
  let J := T.filter (fun i => ¬ dispersion R i ≤ 4 * (M+1))
  have heq : I ∪ J = T := Finset.filter_union_filter_not_eq _ _
  obtain ⟨hmean,hfac⟩ := h M R l hM hr hl f U hf hu
  obtain ⟨n,s,Z,hz⟩ := hfac T
  let read : V →ₗ[ℂ] (Lattice d → ℂ) :=
    LinearMap.pi fun i => (FunLike.evalLinearMap ℂ (Modes d) i).comp V.subtype
  have he (x : V) : embed T (read x) = x.val := by
    have hsub := hT x x.property
    ext i
    by_cases hi : i ∈ T
    · exact embed_at _ hi
    · exact (Finsupp.notMem_support_iff.mp (fun h => hi (support_le (read x) h))).trans
        (Finsupp.notMem_support_iff.mp (fun h => hi (hsub h))).symm
  refine ⟨n, ⟨⟨I,J,Z,s,read,embed T,by rw [heq]; exact hs,
    fun _ h => (Finset.mem_filter.mp h).2, fun _ h => (lt_of_not_ge (Finset.mem_filter.mp h).2).le,
    ?_,?_,?_,?_⟩⟩⟩
  · intro x
    rw [heq,primal,first_diagonal,(hz _).1,(hz _).2.1,← diagonal_form,he]
    simp only [lowered,sub_mul,Finset.sum_sub_distrib,mul_assoc,← Finset.mul_sum]
    unfold shiftedForm freeForm weightForm dispersion deviation
    ring
  · intro x
    rw [heq,primal,second_diagonal,(hz _).1,(hz _).2.1,← diagonal_form]
    unfold fullForm freeForm dispersion
    ring
  · exact fun i hi => column_norm hmean hz i (Finset.mem_filter.mp hi).1
  · intro u
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ T)
      (fun _ _ _ => sq_nonneg _)) ?_
    exact adjoint_bound (add_nonneg hl.1.le hM.le) Z (fun x => (hz x).2.2) u

end Fourier
end Packing.Stability
