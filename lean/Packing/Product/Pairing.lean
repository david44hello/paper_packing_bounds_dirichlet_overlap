-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Pass the weak divergence identity from real compact tests to complex product rows.
module
public import Packing.Core
public import Packing.Product.FiberLift

@[expose] public noncomputable section
open MeasureTheory Set Filter
open scoped RealInnerProductSpace ComplexConjugate
namespace Packing.Product
variable {n r : ℕ} {P : Drum n r}

abbrev GradPair (P : Drum n r) := VField n r P.F × VField n r P.F

/-- Real and imaginary parts of the vertical derivative of a complex test,
together with its integral. -/
def testGraph (P : Drum n r) : Set (GradPair P × ℂ) :=
  {p | ∃ u v : HeatDomain.testFunctions P.F,
    p = ((gradientMap n r P.F u, gradientMap n r P.F v),
      ((∫ x, u.val x : ℝ) : ℂ) + Complex.I * ((∫ x, v.val x : ℝ) : ℂ))}

def pairScale (c : ℂ) (z : GradPair P) : GradPair P :=
  (c.re • z.1 - c.im • z.2, c.im • z.1 + c.re • z.2)

def testFunctional (h : VField n r P.F) : GradPair P →+ ℂ where
  toFun z := -((⟪z.1,h⟫ : ℝ) : ℂ) - Complex.I * ((⟪z.2,h⟫ : ℝ) : ℂ)
  map_zero' := by simp
  map_add' := fun x y => by simp only [Prod.fst_add, Prod.snd_add, inner_add_left]; push_cast; ring

theorem testContinuous (h : VField n r P.F) : Continuous (testFunctional (P := P) h) := by
  change Continuous (fun z : GradPair P =>
    -((⟪z.1,h⟫ : ℝ) : ℂ) - Complex.I * ((⟪z.2,h⟫ : ℝ) : ℂ))
  fun_prop

theorem test_scale (h : VField n r P.F) (c : ℂ) (z : GradPair P) :
    testFunctional h (pairScale c z) = testFunctional h z * c := by
  simp only [testFunctional, AddMonoidHom.coe_mk, ZeroHom.coe_mk, pairScale,
    inner_sub_left, inner_add_left, real_inner_smul_left]
  apply Complex.ext <;> simp <;> ring

theorem test_limit {h : VField n r P.F} (hh : DivOne n r P.F h)
    {z : GradPair P} {c : ℂ} (hz : (z,c) ∈ closure (testGraph P)) :
    testFunctional h z = c := by
  have hc : IsClosed {p : GradPair P × ℂ | testFunctional h p.1 = p.2} :=
    isClosed_eq ((testContinuous (P := P) h).comp continuous_fst) continuous_snd
  refine (closure_minimal ?_ hc hz : _)
  rintro _ ⟨u,v,rfl⟩
  simp [testFunctional,show ∀ u, ⟪gradientMap n r P.F u,h⟫ = -(∫ x, u.val x) from hh]

/-- One output mode. The two analytic inputs are the integral evaluation
on individual product modes and the convergence of differentiated trials
after multiplication by the conjugate output mode. Membership in the closed
graph records exactly the compact-approximation requirement on F. -/
structure RowData (h : VField n r P.F) (A : Entries r)
    (θ : Torus r) (a : Mode r) (T : Expansion P.q (P.energy θ)) where
  col : Mode r → GradPair P
  eval : ∀ b, testFunctional h (col b) = A (labelOf a b)
  form : ∀ v, ∃ z : GradPair P, (z, T.coeff a v) ∈ closure (testGraph P) ∧
    HasSum (fun b => pairScale (T.coeff b v) (col b)) z

def FormRows {M : Modes P} {e t : ℝ} (U : Removal M e t)
    (h : VField n r P.F) (A : Entries r) :=
  ∀ θ, ∀ a ∈ U.out θ, Nonempty (RowData (P := P) h A θ a (M.trials θ))

theorem pairing_of_tests {M : Modes P} {e t : ℝ} {U : Removal M e t}
    {h : VField n r P.F} {A : Entries r} (hh : DivOne n r P.F h)
    (rows : FormRows U h A) : Pairing U A := by
  intro θ a ha v
  obtain ⟨D⟩ := rows θ a ha
  obtain ⟨z,hz,hs⟩ := D.form v
  have hsum := hs.map (testFunctional (P := P) h) (testContinuous (P := P) h)
  rw [test_limit hh hz] at hsum
  exact hsum.congr_fun (fun b => by simp [test_scale,D.eval])

end Packing.Product
