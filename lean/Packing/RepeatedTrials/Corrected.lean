-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Repeated Fourier trials for the cube estimate in section 3.
module
public import Packing.Core
public import Packing.RepeatedTrials.Estimates

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ComplexConjugate InnerProductSpace
namespace Packing.RepeatedTrials
open Classical Stability
variable {d n k r : ℕ} {R b A δ M : ℝ}

variable {f : X d → ℝ} {κ : Cutoffs} {D : Lattice d → ℂ} {Z : ℝ}

/-- Distributional divergence coefficients D include the boundary term. -/
def corrected (κ : Cutoffs) (R : ℝ) (f : X d → ℝ) (D : Lattice d → ℂ) (p q : Lattice d) :=
  2 * ((B κ R p q - diag κ R p) * hat R f (p-q) + diag κ R p * D (p-q))

def defect (κ : Cutoffs) (R : ℝ) (f : X d → ℝ) (D : Lattice d → ℂ) (p q : Lattice d) :=
  diag κ R p * (hat R f (p-q) - D (p-q))

theorem split_pairing (I : Finset (Lattice d)) (a : Modes d) :
    2 * pairing I R (raw κ R f) a =
    pairing I R (corrected κ R f D) a + 2 * pairing I R (defect κ R f D) a := by
  have he (p : Lattice d) :
      (2:ℂ) * (conj (a p) * action I (raw κ R f) a p) =
      conj (a p) * action I (corrected κ R f D) a p +
        (2:ℂ) * (conj (a p) * action I (defect κ R f D) a p) := by
    unfold action
    simp only [Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    unfold raw corrected defect
    ring
  have h := congrArg Complex.re (Finset.sum_congr (s₁ := low R I) rfl (fun p _ => he p))
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,Complex.add_re] at h
  simpa only [pairing, two_mul, Complex.add_re] using h

/-- The energy majorant for the Fourier mass of f and the vector field H. -/
structure Budget (R Z : ℝ) (f : X d → ℝ) (D : Lattice d → ℂ) where
  E : Lattice d → ℝ
  nonneg : ∀ p, 0 ≤ E p
  div : ∀ p, ‖D p‖^2 ≤ E p * ‖wave R p‖^2
  bound : ∀ I : Finset (Lattice d), ∑ p ∈ I, (‖hat R f p‖^2 + E p) ≤ Z

def rowCost (L : ℝ) := 8 * (L^2 + 1)

theorem corrected_bound (hD : Budget R Z f D) {L : ℝ}
    (h : ∀ p q : Lattice d, ‖B κ R p q - diag κ R p‖ ≤ L * ‖wave R (p-q)‖)
    (p q : Lattice d) :
    ‖corrected κ R f D p q‖^2 ≤
      rowCost L * (‖hat R f (p-q)‖^2 + hD.E (p-q)) * ‖wave R (p-q)‖^2 := by
  let l := p-q
  let x := (B κ R p q - diag κ R p) * hat R f l
  let y := diag κ R p * D l
  have hx : ‖x‖^2 ≤ (L * ‖wave R l‖ * ‖hat R f l‖)^2 := by
    apply pow_le_pow_left₀ (norm_nonneg _) _ 2
    unfold x
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (h p q) (norm_nonneg _)
  have hy : ‖y‖^2 ≤ hD.E l * ‖wave R l‖^2 := by
    refine le_trans ?_ (hD.div l)
    unfold y
    rw [norm_mul]
    exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _) (diag_le _ _ _)) 2
  change ‖(2:ℂ) * (x+y)‖^2 ≤ rowCost L * (‖hat R f l‖^2 + hD.E l) * ‖wave R l‖^2
  rw [norm_mul,Complex.norm_ofNat,mul_pow]
  have ha := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) 2
  unfold rowCost
  linarith only [ha,hx,hy,sq_nonneg (‖x‖-‖y‖),
    mul_nonneg (mul_nonneg (sq_nonneg L) (hD.nonneg l)) (sq_nonneg ‖wave R l‖),
    mul_nonneg (sq_nonneg ‖hat R f l‖) (sq_nonneg ‖wave R l‖)]

/-- The only tolerated error in the divergence test is the truncation error.
All extra indices outside the support have zero contribution. -/
def smallDefect (κ : Cutoffs) (R b : ℝ) (f : X d → ℝ) (D : Lattice d → ℂ)
    (a : Modes d) : Prop :=
  ∀ I : Finset (Lattice d), a.support ⊆ I → (∀ p ∈ I, b ≤ deviation (wave R p)) →
    2 * pairing I R (defect κ R f D) a ≤ weightForm R b a

theorem rows_of_budget (hR : 0 < R) (hb : b ∈ Ioo (0 : ℝ) (1/8))
    (hf : Potential (cube d R) f 1) (hD : Budget R Z f D)
    {L : ℝ} (h : ∀ p q : Lattice d, ‖B κ R p q - diag κ R p‖ ≤ L * ‖wave R (p-q)‖)
    (ha : rowCost L ≤ A) (T : Output n →ₗ[ℂ] Modes d)
    (hs : ∀ x, retained R b (T x)) (hn : ∀ x, weightForm R b (T x) = ‖x‖^2)
    (hd : ∀ x, smallDefect κ R b f D (T x)) :
    ∃ k : ℕ, ∃ J : Output n →ₗ[ℂ] Output k,
      (∀ x, perturbation κ R f (T x) ≤ A * ‖x‖^2 + ‖x‖ * ‖J x‖) ∧
      ∃ r : ℕ, Nonempty (Rows J d R b A Z r) := by
  have hz : 0 ≤ Z := by simpa using hD.bound ∅
  have hL : 0 ≤ rowCost L := by unfold rowCost; positivity
  refine realize_rows hb T hs hn (fun p => rowCost L * (‖hat R f p‖^2 + hD.E p))
    (fun p => mul_nonneg hL (add_nonneg (sq_nonneg _) (hD.nonneg _))) ?_
    (corrected_bound hD h) ?_
  · intro I
    rw [← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left (hD.bound I) hL).trans (mul_le_mul_of_nonneg_right ha hz)
  · intro I hs' hi x
    have hu := perturbation_bound κ hR hf hb hi (T x) (hs' x)
    rw [split_pairing (D := D)] at hu
    have hA : 2 ≤ A := le_trans (by unfold rowCost; nlinarith [sq_nonneg L]) ha
    linarith only [hu,hd x I (hs' x) hi,hn x,mul_le_mul_of_nonneg_right hA (sq_nonneg ‖x‖)]

end Packing.RepeatedTrials
