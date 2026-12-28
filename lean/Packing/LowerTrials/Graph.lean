-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Represent the periodic Dirichlet form by weighted square summable coefficients.
module
public import Packing.Core
public import Packing.LowerTrials.Bands

@[expose] public noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace Packing.LowerTrials
open Filler
variable {d n K J a : ℕ} {R t γ b A C : ℝ} {Z : Cell d}

open Filter Topology
variable {u v : Coeff d} {U : Set (X d)}

def α (R : ℝ) (p : Lattice d) := Real.sqrt (1 + ‖frequency R p‖ ^ 2)

theorem one_le_α (R : ℝ) (p : Lattice d) : 1 ≤ α R p :=
  Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖frequency R p‖])

theorem α_pos (R : ℝ) (p : Lattice d) : 0 < α R p :=
  zero_lt_one.trans_le (one_le_α R p)

theorem α_sq (R : ℝ) (p : Lattice d) : (α R p)^2 = 1 + ‖frequency R p‖ ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem div_norm (R : ℝ) (p : Lattice d) (c : ℂ) :
    ‖c / (α R p : ℂ)‖ ≤ ‖c‖ := by
  rw [norm_div,Complex.norm_real,Real.norm_of_nonneg (α_pos _ _).le]
  exact div_le_self (norm_nonneg _) (one_le_α _ _)

def down (R : ℝ) : Coeff d →ₗ[ℂ] Coeff d where
  toFun v := ⟨fun p => v p / (α R p : ℂ), by
    have hs : Summable (fun p => ‖v p / (α R p : ℂ)‖ ^ 2) :=
      Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun p =>
        pow_le_pow_left₀ (norm_nonneg _) (div_norm R p _) 2) (parseval v).summable
    exact memℓp_gen (by simpa using hs)⟩
  map_add' := by
    intro u v
    apply lp.ext
    funext p
    exact add_div _ _ _
  map_smul' := by
    intro c u
    apply lp.ext
    funext p
    exact mul_div_assoc c _ _

theorem down_at (R : ℝ) (u : Coeff d) (p : Lattice d) :
    down R u p = u p / (α R p : ℂ) := rfl

theorem up_at (R : ℝ) (u : Coeff d) (p : Lattice d) :
    (α R p : ℂ) * down R u p = u p := mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (α_pos _ _).ne')

theorem up_sq (R : ℝ) (u : Coeff d) (p : Lattice d) :
    (1 + ‖frequency R p‖ ^ 2) * ‖down R u p‖ ^ 2 = ‖u p‖ ^ 2 := by
  conv_rhs => rw [← up_at R u p, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
    sq_abs, α_sq]

theorem down_cont (R : ℝ) : Continuous (down (d := d) R) := by
  refine ((down R).mkContinuous 1 ?_).continuous
  intro u
  rw [one_mul]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  exact hasSum_le (fun p => pow_le_pow_left₀ (norm_nonneg _) (div_norm R p _) 2)
    (parseval _) (parseval _)

theorem graph_energy (R : ℝ) (u : Coeff d) :
    HasSum (fun p => ‖frequency R p‖ ^ 2 * ‖down R u p‖ ^ 2)
      (‖u‖ ^ 2 - ‖down R u‖ ^ 2) := by
  refine ((parseval u).sub (parseval (down R u))).congr_fun fun p => ?_
  have h := up_sq R u p
  linarith

theorem weighted_exists (R : ℝ) {f : Lattice d → ℂ}
    (h : Summable (fun p => (1 + ‖frequency R p‖ ^ 2) * ‖f p‖ ^ 2)) :
    ∃ v : Coeff d, ∀ p, down R v p = f p := by
  let g := fun p => (α R p : ℂ) * f p
  have hs : Summable (fun p => ‖g p‖ ^ 2) := by
    simp only [g, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, α_sq]
    exact h
  refine ⟨⟨g,memℓp_gen (by simpa using hs)⟩, fun p => ?_⟩
  change (α R p : ℂ) * f p / (α R p : ℂ) = _
  exact mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr (α_pos _ _).ne')

def Test (R : ℝ) (U : Set (X d)) (v : Coeff d) : Prop :=
  ∃ a ∈ HeatDomain.testFunctions U, ∃ b ∈ HeatDomain.testFunctions U,
    ∀ p, down R v p = coeff R a b p

theorem test_dirichlet (h : Test R U u) : Dirichlet R U (down R u) := by
  intro ε hε
  obtain ⟨a,ha,b,hb,he⟩ := h
  exact ⟨a,ha,b,hb, fun s => by simp [he,hε.le]⟩

theorem limit_dirichlet (h : u ∈ closure {v | Test R U v}) : Dirichlet R U (down R u) := by
  intro ε hε
  obtain ⟨v,⟨a,ha,b,hb,he⟩,hv⟩ := Metric.mem_closure_iff.mp h _ (Real.sqrt_pos.mpr hε)
  refine ⟨a,ha,b,hb,fun s => ?_⟩
  simp_rw [← he]
  have ht : ‖u-v‖ ^ 2 ≤ ε := by
    rw [dist_eq_norm] at hv
    exact (pow_le_pow_left₀ (norm_nonneg _) hv.le 2).trans_eq (Real.sq_sqrt hε.le)
  refine le_trans ?_ (((parseval (u-v)).summable.sum_le_tsum s (fun _ _ => sq_nonneg _)).trans
    ((parseval (u-v)).tsum_eq.trans_le ht))
  apply Finset.sum_le_sum
  intro p _
  rw [← up_sq R (u-v), map_sub]
  exact le_rfl

end Packing.LowerTrials
