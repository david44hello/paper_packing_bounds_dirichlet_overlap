-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Represent the fields by weighted rows using the periodic H1 test spaces and convolution identities.
module
public import Packing.Core
public import Packing.Filler.Rows

@[expose] public noncomputable section
open MeasureTheory Set
namespace Packing.Filler

open scoped InnerProductSpace ComplexConjugate Function
variable {d J m : ℕ} {R t γ M : ℝ} {E : Finset (Lattice d)} {v : Fin J → Vector R γ t E}

/-- Unitary Fourier coefficients on the period cell. -/
def coeff (R : ℝ) (a b : X d → ℝ) (p : Lattice d) : ℂ :=
  (∫ x in cube d R, ((a x : ℂ) + Complex.I * b x) * wave (-⟪frequency R p, x⟫_ℝ)) /
    Real.sqrt (R ^ d)

/-- Approximation by compactly supported tests in the periodic H¹ norm.
The finite partial sums encode the squared norm without any convention for
divergent infinite sums. -/
def Dirichlet (R : ℝ) (U : Set (X d)) (f : Coeff d) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ a ∈ HeatDomain.testFunctions U, ∃ b ∈ HeatDomain.testFunctions U,
    ∀ s : Finset (Lattice d),
      ∑ p ∈ s, (1 + ‖frequency R p‖ ^ 2) * ‖f p - coeff R a b p‖ ^ 2 ≤ ε

structure Places (Z : Cell d) (R : ℝ) (n : ℕ) where
  move : Fin n → X d ≃ᵢ X d
  inside : ∀ i, move i '' Z.Q ⊆ cube d R
  disjoint : Pairwise (Disjoint on (fun i => move i '' Z.Q))

variable {n : ℕ} {Z : Cell d}

def Places.set (P : Places Z R n) (U : Set (X d)) := ⋃ i, P.move i '' U

def Reproduces (P : Places Z R n) (K : Lattice d → ℂ) (E : Finset (Lattice d)) : Prop :=
  ∀ f h : Coeff d, Dirichlet R (P.set Z.U) f → Dirichlet R (P.set Z.G) h →
    ∀ p ∈ E, HasSum (fun q => K (p - q) * (f + h) q) (f p)

def rootWeight (R γ t : ℝ) (q : Lattice d) :=
  if -t < excess R q then Real.sqrt (t / shiftM R γ t q) else 0

/-- Membership of the two components and exact normalization of the
shifted input, including the phases of its Fourier coefficients. -/
structure Components (v : Fin J → Vector R γ t E) (P : Places Z R n) : Prop where
  inner : ∀ j, Dirichlet R (P.set Z.U) (v j).f
  outer : ∀ j, Dirichlet R (P.set Z.G) ((v j).u - (v j).f)
  phase : ∀ j q, (Real.sqrt (v j).μ : ℂ) * (rootWeight R γ t q : ℂ) * (v j).w q = (v j).u q

private def entry (R γ t : ℝ) (K : Lattice d → ℂ) (p q : Lattice d) :=
  conj (K (p - q) * (rootWeight R γ t q : ℂ))

private theorem entry_energy {K : Lattice d → ℂ} (p q : Lattice d)
    (ht : 0 < t) (hg : 0 < γ) (h : entry R γ t K p q ≠ 0) :
    -t < excess R q ∧ shiftM R γ t q * ‖entry R γ t K p q‖ ^ 2 = t * ‖K (p - q)‖ ^ 2 := by
  by_cases hx : -t < excess R q
  · have hm : 0 < shiftM R γ t q := by unfold shiftM; nlinarith
    refine ⟨hx, ?_⟩
    rw [entry, rootWeight, ite_eq_left hx, RCLike.norm_conj, norm_mul, mul_pow,
      Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)]
    field_simp
  · simp [entry, rootWeight, hx] at h

private theorem entry_mem {K : Lattice d → ℂ} (p : Lattice d) (hp : p ∈ E)
    (ht : 0 < t) (hg : 0 < γ) (hg' : γ < 1 / 4) (hk : WeightedSum R t E K M) :
    Memℓp (entry R γ t K p) 2 := by
  have hsum : Summable (fun l => ‖K l‖ ^ 2 * angularSum R t E l) :=
    summable_of_sum_le (fun l => mul_nonneg (sq_nonneg _)
      (Finset.sum_nonneg fun _ _ => by unfold invWeight; positivity)) hk
  have hs := (hsum.comp_injective (Equiv.subLeft p).injective).mul_left (8 / γ)
  have hh : Summable (fun q => ‖entry R γ t K p q‖ ^ 2) := by
    apply Summable.of_nonneg_of_le (fun _ => sq_nonneg _) _ hs
    intro q
    change _ ≤ 8 / γ * (‖K (p - q)‖ ^ 2 * angularSum R t E (p - q))
    have hJ : invWeight R t q ≤ angularSum R t E (p - q) := by
      have hle := Finset.single_le_sum (f := fun i => invWeight R t (i - (p - q)))
        (fun _ _ => by unfold invWeight; positivity) hp
      rw [sub_sub_cancel] at hle
      exact hle
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hJ (sq_nonneg _)) (by positivity))
    unfold invWeight
    by_cases hz : entry R γ t K p q = 0
    · rw [hz, norm_zero, zero_pow (by decide : 2 ≠ 0)]
      positivity
    obtain ⟨h, he⟩ := entry_energy p q ht hg hz
    have hw := compare_weights ht hg hg' h
    field_simp
    linarith only [mul_le_mul_of_nonneg_right hw (sq_nonneg ‖entry R γ t K p q‖), he]
  exact memℓp_gen (by simpa using hh)

theorem Components.rows {P : Places Z R n} {K : Lattice d → ℂ} (h : Components v P)
    (hf : Reproduces P K E) (ht : 0 < t) (hg : 0 < γ) (hg' : γ < 1 / 4)
    (hk : WeightedSum R t E K M) : Nonempty (FieldRows v K) := by
  let row : Lattice d → Coeff d := fun p => if hp : p ∈ E then
    ⟨entry R γ t K p, entry_mem p hp ht hg hg' hk⟩ else 0
  have heq (p : Lattice d) (hp : p ∈ E) (q) : row p q = entry R γ t K p q := by
    unfold row
    rw [dite_eq_left hp]
    rfl
  refine ⟨⟨row, ?_, ?_⟩⟩
  · intro j p hp
    have hK := hf _ _ (h.inner j) (h.outer j) p hp
    rw [add_sub_cancel] at hK
    have hval : (v j).f p = (Real.sqrt (v j).μ : ℂ) * ⟪row p, (v j).w⟫_ℂ := by
      apply hK.unique
      convert (lp.hasSum_inner (𝕜 := ℂ) (row p) (v j).w).mul_left
        (Real.sqrt (v j).μ : ℂ) using 1
      funext q
      rw [RCLike.inner_apply, heq p hp, entry, starRingEnd_self_apply, ← h.phase]
      ring
    have hp' := (v j).positive
    rw [hval, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt hp'.le, norm_inner_symm]
    field_simp
  · intro p hp q
    rw [heq p hp q]
    exact entry_energy p q ht hg

end Packing.Filler
