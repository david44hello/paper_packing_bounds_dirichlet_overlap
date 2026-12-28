-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Complexify the approximate min-max spaces and prove attainment at the closed count.
module
public import Packing.Core
public import Packing.LowerTrials.Limits
public import Packing.LowerTrials.TestSpace

@[expose] public noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace Packing.LowerTrials
open Filler
variable {d n K J a : ℕ} {R t γ b A C : ℝ} {Z : Cell d}

open RepeatedTrials HeatDomain
variable {U : Set (X d)} {W : Density d A} {E : ℝ}

theorem shifted_rayleigh {ε : ℝ}
    (B : BasisTests U (fun x => W.val x + (E-1)) ε n) (x : Fin n → ℝ) :
    let a := linearTest B.e x
    energy a.val ≤ (E+ε) * mass a.val + ∫ t, W.val t * a.val t ^ 2 := by
  intro a
  have hh : energy a.val - (∫ t in U, (W.val t + (E-1)) * a.val t ^ 2) ≤
      (1+ε) * mass a.val := B.rayleigh x
  rw [shift_identity] at hh
  linarith

theorem tests_almost (hR : 0 < R) (hs : U ⊆ cube d R) (h : smooth U W E n) :
    Almost (tests hR hs) W hR E n := by
  intro ε hε
  obtain ⟨B⟩ := basis_tests h hε
  let a := uRe B.e
  let b := uIm B.e
  have choose_v (x : Fin n → ℂ) : ∃ v : Coeff d, ∀ p, down R v p = coeff R (a x) (b x) p :=
    weighted_exists R (coeff_total hR hs (a x) (b x)).summable
  choose v hv using choose_v
  have eq (x : Fin n → ℂ) (p) : v x p = (α R p : ℂ) *
      ((Real.sqrt (R^d) : ℂ) * coeffMap R B.e x p) := by
    rw [← up_at R (v x) p, hv, coeff_scaled hR hs, RepeatedTrials.coeff_eq]
  let T : (Fin n → ℂ) →ₗ[ℂ] Coeff d := {
    toFun := v
    map_add' := by
      intro x y
      apply lp.ext
      funext p
      simp only [eq,map_add,FunLike.coe_add,Pi.add_apply,mul_add]
    map_smul' := by
      intro c x
      apply lp.ext
      funext p
      simp only [eq,map_smul,FunLike.coe_smul,Pi.smul_apply,RingHom.id_apply,smul_eq_mul]
      ring }
  refine ⟨T, fun y => ⟨⟨_,(a y).property,_,(b y).property,hv y⟩,?_,?_⟩⟩
  · have he := (test_norm hR hs _ _ (hv y)).1
    rw [← mass_testC,show (∫ t, ‖testC (a y) (b y) t‖ ^ 2) = sumSq y from B.mass y] at he
    exact he
  · change ‖v y‖ ^ 2 ≤ (1+E+ε) * ‖down R (v y)‖ ^ 2 + cost W hR (down R (v y))
    have h1 : energy (a y).val ≤ (E+ε) * mass (a y).val +
        ∫ t, W.val t * (a y).val t ^ 2 := shifted_rayleigh B (fun i => (y i).re)
    have h2 : energy (b y).val ≤ (E+ε) * mass (b y).val +
        ∫ t, W.val t * (b y).val t ^ 2 := shifted_rayleigh B (fun i => (y i).im)
    obtain ⟨hm,he⟩ := test_norm hR hs _ _ (hv y)
    rw [he,hm,test_cost hR hs _ _ (hv y)]
    linarith

theorem attainment (d : ℕ) : Attainment d := by
  intro R A E W U m _ hR _ hs hu
  exact exact_limit hR (tests_almost hR hs hu) (fun _ hv => hv)

end Packing.LowerTrials
