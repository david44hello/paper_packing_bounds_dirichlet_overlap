-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Construct the finite error rows and prove the center phase identity.
module
public import Packing.Core
public import Packing.LowerTrials.Moments
public import Packing.LowerTrials.Normalize

@[expose] public noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace Packing.LowerTrials
open Filler
variable {d n K J a : ℕ} {R t γ b A C : ℝ} {Z : Cell d}

variable {I : Finset (Lattice d)} {u w : Coeff d} {μ : ℝ}

def rad (_K : ℕ) (r a : ℝ) := wave (r*a) - wave a
def rem (K : ℕ) (_r a : ℝ) := wave a - taylor K (Complex.I * a)

/-- A row is conjugated to work with the inner product linear in the second slot. -/
def row (I : Finset (Lattice d)) (g : Fin I.card → ℂ) : Coeff d :=
  ∑ i, lp.single 2 (index I i) (conj (g i))

theorem row_at (g : Fin I.card → ℂ) (i : Fin I.card) :
    row I g (index I i) = conj (g i) := by
  rw [row, FunLike.coe_sum, Finset.sum_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ h
    simp [Pi.single_eq_of_ne ((index_inj I).ne h.symm)]
  · simp

theorem row_eval (g : Fin I.card → ℂ) (w : Coeff d) :
    ⟪row I g, w⟫_ℂ = ∑ i, w (index I i) * g i := by
  simp only [row, sum_inner, lp.inner_single_left, RCLike.inner_apply, starRingEnd_self_apply]

theorem row_norm (g : Fin I.card → ℂ) :
    ‖row I g‖ ^ 2 = ∑ i, ‖g i‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow, ← RCLike.ofReal_eq_complex_ofReal, ← inner_self_eq_norm_sq_to_K, row_eval,
    RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [row_at, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

def entry (R γ t : ℝ) (err : ℝ → ℝ → ℂ) (x c ξ : X d) (p : Lattice d) : ℂ :=
  phase ξ c * err ‖ξ‖ (angle ξ (x-c)) /
    ((Real.sqrt (R^d) * Real.sqrt (shiftM R γ t p) : ℝ) : ℂ)

def errRow (R γ t : ℝ) (I : Finset (Lattice d)) (err : ℝ → ℝ → ℂ)
    (x c : X d) : Coeff d :=
  row I fun i => entry R γ t err x c (frequency R (index I i)) (index I i)

theorem entry_norm (err : ℝ → ℝ → ℂ) (x c : X d) (i : Fin I.card) :
    ‖entry R γ t err x c (frequency R (index I i)) (index I i)‖ ^ 2 =
    (band R γ t I).weight i * ‖err ‖frequency R (index I i)‖
      (angle (frequency R (index I i)) (x-c))‖ ^ 2 := by
  rw [entry, norm_div, div_pow, norm_mul, norm_phase, one_mul, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, div_eq_inv_mul]
  simp only [band, inv_pow]

theorem rows_norm (K : ℕ) (x c : X d) :
    ‖errRow R γ t I (rad K) x c‖ ^ 2 + ‖errRow R γ t I (rem K) x c‖ ^ 2 =
      ∑ i : Fin I.card, (band R γ t I).weight i * waveError K
        ((band R γ t I).radius i) (angle (frequency R (index I i)) (x-c)) := by
  simp only [errRow, row_norm, ← Finset.sum_add_distrib, entry_norm, ← mul_add]
  rfl

def synth (R : ℝ) (I : Finset (Lattice d)) (u : Coeff d) (x : X d) : ℂ :=
  ∑ i, u (index I i) * phase (frequency R (index I i)) x / (Real.sqrt (R^d) : ℂ)

def Cancels (R : ℝ) (K : ℕ) (I : Finset (Lattice d)) (u : Coeff d) (c : X d) :=
  ∀ z : X d, ∑ i, u (index I i) * phase (frequency R (index I i)) c *
    taylor K (Complex.I * angle (frequency R (index I i)) z) = 0

theorem row_scale (h : Normalized R γ t u w μ)
    (hg : 0 < γ) (ht : 0 < t) (hi : mid R t C I)
    (err : ℝ → ℝ → ℂ) (x c : X d) :
    (Real.sqrt (t * μ) : ℂ) * ⟪errRow R γ t I err x c, w⟫_ℂ =
      (∑ i, u (index I i) * phase (frequency R (index I i)) c *
        err ‖frequency R (index I i)‖ (angle (frequency R (index I i)) (x-c))) /
          (Real.sqrt (R^d) : ℂ) := by
  rw [errRow, row_eval, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hn := hi.pos hg ht i
  rw [← mul_assoc, ← h.scale, weight, entry, Complex.ofReal_mul]
  have hs : (Real.sqrt (shiftM R γ t (index I i)) : ℂ) ≠ 0 := by positivity
  field_simp

/-- The retained low part is the sum of the radial and Taylor error maps
on the kernel of the moment constraints. -/
theorem synth_identity (h : Normalized R γ t u w μ) (hg : 0 < γ) (ht : 0 < t)
    (ht' : t < 1 / 32) (hi : mid R t C I) (x c : X d) (hz : Cancels R K I u c) :
    (Real.sqrt (t * μ) : ℂ) * (⟪errRow R γ t I (rad K) x c, w⟫_ℂ +
      ⟪errRow R γ t I (rem K) x c, w⟫_ℂ) = synth R I u x := by
  rw [mul_add, row_scale h hg ht hi, row_scale h hg ht hi, ← add_div, synth,
    ← Finset.sum_div, ← Finset.sum_add_distrib]
  congr 1
  rw [← sub_zero (∑ i, u (index I i) * phase (frequency R (index I i)) x),
    ← hz (x-c), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [rad, rem, ← center_phase (hi.nonzero ht' i) x c]
  ring

theorem err_measurable {c : X d → X d} (hc : Measurable c)
    {err : ℝ → ℝ → ℂ} (he : ∀ r, Continuous (err r)) (w : Coeff d) :
    Measurable (fun x => ⟪errRow R γ t I err x (c x), w⟫_ℂ) := by
  simp only [errRow, row_eval, entry, phase, angle, wave]
  apply Finset.measurable_fun_sum
  intro i _
  have h := (he ‖frequency R (index I i)‖).measurable
  exact measurable_const.mul ((Measurable.mul (by fun_prop) (h.comp (by fun_prop))).div_const _)

end Packing.LowerTrials
