-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Evaluate individual gradient pairings by integration in base and torus coordinates.
module
public import Packing.Core
public import Packing.Product.Pairing

@[expose] public noncomputable section
open MeasureTheory Set
open scoped RealInnerProductSpace ComplexConjugate
namespace Packing.Product

local instance columnMeasure : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance columnProb : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {n r : ℕ} {P : Drum n r} {C : ℝ}

namespace Drum
variable (P : Drum n r)

def pull (x : X n) (y : Fin r → ℝ) := join (P.k⁻¹ • x) (P.R • y)
def jac := P.k ^ n * (P.R ^ r)⁻¹

theorem pull_inside {x : X n} {y : Fin r → ℝ} (h : P.pull x y ∈ P.F) :
    x ∈ P.base ∧ y ∈ cell (0 : Lattice r) := by
  obtain ⟨hb, hj⟩ := P.sub h
  constructor
  · refine ⟨P.k⁻¹ • x, ?_, smul_inv_smul₀ P.hk.ne' x⟩
    simpa [pull,join] using! hb
  · intro j
    specialize hj j
    simp [pull,join] at hj
    simp
    exact ⟨pos_of_mul_pos_right hj.1 P.hR.le,
      (lt_of_mul_lt_mul_left (by simpa using hj.2 : P.R * y j < P.R * 1) P.hR.le).le⟩

theorem pull_integral {f : X (n+r) → ℂ} (hf : IntegrableOn f P.F) :
    (∫ x in P.base, ∫ y in cell (0 : Lattice r), P.F.indicator f (P.pull x y)) =
      (P.jac : ℂ) * ∫ z in P.F, f z := by
  let g := P.F.indicator f
  have hi : Integrable g := (integrable_indicator_iff P.hF.measurableSet).mpr hf
  have h := (join_integral hi).2
  let m := fun x : X n => ∫ y : Fin r → ℝ, g (join x y)
  have he (x : X n) : (∫ y in cell (0 : Lattice r), g (P.pull x y)) =
      ((P.R ^ r)⁻¹ : ℝ) • m (P.k⁻¹ • x) := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun y hy => indicator_of_notMem (fun hh => hy (P.pull_inside hh).2) f)]
    simpa only [Module.finrank_pi, Fintype.card_fin, pull, g, m] using
      Measure.integral_comp_smul_of_nonneg volume
        (fun y : Fin r → ℝ => g (join (P.k⁻¹ • x) y)) P.R (hR := P.hR.le)
  change (∫ x in P.base, ∫ y in cell (0 : Lattice r), g (P.pull x y)) = _
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := P.base)
    (fun x hx => setIntegral_eq_zero_of_forall_eq_zero (fun y _ =>
      indicator_of_notMem (fun hh => hx (P.pull_inside hh).1) f))]
  change (∫ x, ∫ y in cell (0 : Lattice r), g (P.pull x y)) = _
  simp_rw [he]
  rw [integral_smul, Measure.integral_comp_smul_of_nonneg volume m P.k⁻¹
    (hR := (inv_pos.mpr P.hk).le), finrank_euclideanSpace, Fintype.card_fin, inv_pow, inv_inv]
  change (∫ x, m x) = ∫ z, g z at h
  rw [h, smul_smul, mul_comm, Complex.real_smul]
  unfold g jac
  rw [integral_indicator P.hF.measurableSet]
end Drum

def evalTest (h : VField n r P.F) (z : GradPair P) (x : X (n+r)) : ℂ :=
  -((⟪z.1 x,h x⟫ : ℝ) : ℂ) - Complex.I * ((⟪z.2 x,h x⟫ : ℝ) : ℂ)

theorem test_integral (h : VField n r P.F) (z : GradPair P) :
    IntegrableOn (evalTest h z) P.F ∧
    (∫ x in P.F, evalTest h z x) = testFunctional h z := by
  have hi := (L2.integrable_inner (𝕜 := ℝ) z.1 h).ofReal (𝕜 := ℂ)
  have hj := (L2.integrable_inner (𝕜 := ℝ) z.2 h).ofReal (𝕜 := ℂ)
  have hk : Integrable (fun x => Complex.I * ((⟪z.2 x,h x⟫ : ℝ) : ℂ))
      (volume.restrict P.F) := hj.const_mul Complex.I
  refine ⟨hi.neg.sub hk, ?_⟩
  unfold evalTest
  have hi' : Integrable (fun x => -((⟪z.1 x,h x⟫ : ℝ) : ℂ)) (volume.restrict P.F) := hi.neg
  refine (integral_sub hi' hk).trans ?_
  rw [integral_neg, integral_const_mul, integral_complex_ofReal, integral_complex_ofReal]
  simp only [testFunctional, AddMonoidHom.coe_mk, ZeroHom.coe_mk, L2.inner_def]

namespace Field
variable (F : Field P C)

def modeFactor (phi : ℕ → BaseL2 P) (i : Index r) (x : X n) (y : Torus r) (j : Fin r) : ℂ :=
  conj (phi i.2.2 x) * phi i.2.1 x * Complex.I *
    (P.freq i.1 j : ℂ) * UnitAddTorus.mFourier (-i.1) y

def integrand (i : Index r) (x : X n) (y : Torus r) : ℂ :=
  ∑ j, modeFactor F.phi i x y j * F.h x j y

theorem integrand_integral (i : Index r) (x : X n) :
    (∫ y : Torus r, F.integrand i x y) =
    conj (F.phi i.2.2 x) * F.phi i.2.1 x * fcoeff P F.h i.1 x := by
  have hi (j : Fin r) : Integrable (fun y : Torus r => modeFactor F.phi i x y j * F.h x j y) := by
    have hj := (Lp.memLp (F.h x j)).integrable (by norm_num)
    let hm := UnitAddTorus.mFourier (-i.1)
    have hh : Integrable (fun y => hm y * F.h x j y) :=
      hj.bdd_mul hm.continuous.aestronglyMeasurable (ae_of_all _ hm.norm_coe_le_norm)
    simp only [modeFactor, mul_assoc]
    exact (((hh.const_mul (P.freq i.1 j : ℂ)).const_mul Complex.I).const_mul
      (F.phi i.2.1 x)).const_mul (conj (F.phi i.2.2 x))
  unfold integrand
  rw [integral_finsetSum _ (fun j _ => hi j)]
  unfold fcoeff divCoeff modeFactor UnitAddTorus.mFourierCoeff
  simp only [Finset.mul_sum, smul_eq_mul, mul_assoc, integral_const_mul]

theorem matrix_integral (i : Index r) :
    F.A i = ∫ x in P.base, ∫ y in cell (0 : Lattice r),
      F.integrand i x (fun j => y j) := by
  rw [A,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [F.mul i.1 i.2.1] with x hx
  have h := F.integrand_integral i x
  rw [UnitAddTorus.integral_preimage _ (fun _ => 0)] at h
  have he : {y : Fin r → ℝ | ∀ j, y j ∈ Ioc 0 (0+1)} = cell (0 : Lattice r) := by simp [cell]
  rw [he] at h
  rw [h, hx, RCLike.inner_apply']
  ring
end Field


/-- The y-derivative of the product of an input wave and the conjugate
output wave on F. In normalized coordinates the phase cancels. The factor
k multiplies the gradient and jac is the product of the two normalizations. -/
def Column (phi : ℕ → BaseL2 P) (i : Index r) (z : GradPair P) : Prop :=
  ∀ᵐ x ∂volume.restrict P.base, ∀ᵐ y ∂volume.restrict (cell (0 : Lattice r)),
    P.pull x y ∈ P.F → ∀ j : Fin r,
      ((z.1 (P.pull x y) j : ℝ) : ℂ) + Complex.I * ((z.2 (P.pull x y) j : ℝ) : ℂ) =
      -(P.jac : ℂ) * P.k * Field.modeFactor phi i x (fun a => y a) j

theorem eval_sum (h : VField n r P.F) (z : GradPair P) (x : X (n+r)) :
    evalTest h z x = ∑ j, -(((z.1 x j : ℝ) : ℂ) + Complex.I * ((z.2 x j : ℝ) : ℂ)) *
      ((h x j : ℝ) : ℂ) := by
  simp only [evalTest, PiLp.inner_apply, Real.inner_apply, Complex.ofReal_sum,
    Complex.ofReal_mul, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem evaluate_column (F : Field P C) (i : Index r) (z : GradPair P)
    {h : VField n r P.F} (hr : P.Represents h F.h) (he : Column F.phi i z) :
    testFunctional h z = F.A i := by
  have hk := P.hk
  have hR := P.hR
  have hj : 0 < P.jac := by unfold Drum.jac; positivity
  apply mul_left_cancel₀ (show (P.jac : ℂ) ≠ 0 by exact_mod_cast hj.ne')
  obtain ⟨hi,hf⟩ := test_integral h z
  rw [← hf, ← P.pull_integral hi, F.matrix_integral, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hr,he] with x hx he'
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hx,he'] with y hy he''
  by_cases hw : P.pull x y ∈ P.F
  · rw [indicator_of_mem hw, eval_sum, Field.integrand, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [he'' hw j, hy j]
    change _ = _ * (_ * ((P.k * P.extY h (P.pull x y) j : ℝ) : ℂ))
    rw [Drum.extY, indicator_of_mem hw]
    push_cast
    ring
  · rw [indicator_of_notMem hw, Field.integrand]
    simp only [hy]
    have hx' : P.extY h (join (P.k⁻¹ • x) (P.R • y)) = 0 := indicator_of_notMem hw _
    simp [hx']


/-- Geometric form-domain data. Every column is fixed by the actual product
waves. No row evaluation or divergence identity is part of this input. -/
structure FormConvergence (P : Drum n r) (phi : ℕ → BaseL2 P)
    (θ : Torus r) (a : Mode r) (T : Expansion P.q (P.energy θ)) where
  col : Mode r → GradPair P
  shape : ∀ b, Column phi (labelOf a b) (col b)
  limit : ∀ v, ∃ z : GradPair P, (z, T.coeff a v) ∈ closure (testGraph P) ∧
    HasSum (fun b => pairScale (T.coeff b v) (col b)) z

def ProductForm {M : Modes P} {e t : ℝ} (U : Removal M e t) (phi : ℕ → BaseL2 P) :=
  ∀ θ, ∀ a ∈ U.out θ, Nonempty (FormConvergence P phi θ a (M.trials θ))

theorem product_pairing {M : Modes P} {e t : ℝ} {U : Removal M e t}
    {h : VField n r P.F} {F : Field P C} (hh : DivOne n r P.F h)
    (rep : P.Represents h F.h) (form : ProductForm U F.phi) : Pairing U F.A := by
  apply pairing_of_tests hh
  intro θ a ha
  obtain ⟨w⟩ := form θ a ha
  exact ⟨w.col, fun b => evaluate_column F (labelOf a b) (w.col b) rep (w.shape b), w.limit⟩

end Packing.Product
