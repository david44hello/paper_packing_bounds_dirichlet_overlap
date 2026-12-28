-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Repeated Fourier trials for the cube estimate in section 3.
module
public import Packing.Core
public import Packing.RepeatedTrials.Reduction

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ComplexConjugate InnerProductSpace
namespace Packing.RepeatedTrials
open Classical Stability
variable {d n k r : ℕ} {R b A δ M : ℝ}

open HeatDomain (testFunctions mass energy)
variable {G : Set (X d)} {W : X d → ℝ} {η : ℝ}

def linearTest (e : Fin n → testFunctions G) (x : Fin n → ℝ) : testFunctions G :=
  ∑ i, x i • e i

structure BasisTests (G : Set (X d)) (W : X d → ℝ) (η : ℝ) (n : ℕ) where
  e : Fin n → testFunctions G
  normalized : ∀ x, mass (linearTest e x).val = ∑ i, (x i)^2
  rayleigh : ∀ x, let a := (linearTest e x).val
    energy a - (∫ y in G, W y * a y ^ 2) ≤ (1+η) * mass a

theorem basis_tests (h : Trials G W 1 n) (hη : 0 < η) :
    Nonempty (BasisTests G W η n) := by
  obtain ⟨V,hV,hv,hdim,hcost⟩ := h η hη
  let incl := Submodule.inclusion hv
  let L := (Shell.valueMap G G).comp incl
  have hinj : Function.Injective L := by
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro u hu
    have hm : mass u.val = 0 := by
      change mass (incl u).val = _
      rw [← Shell.value_mass (Subset.rfl),show Shell.valueMap G G (incl u) = 0 from hu]
      simp
    exact Subtype.ext (by
      by_contra hne
      exact (HeatDomain.mass_pos (hv u.property) hne).ne' hm)
  let E := LinearEquiv.ofInjective L hinj
  let b := stdOrthonormalBasis ℝ (LinearMap.range L)
  rw [← hdim,← LinearMap.finrank_range_of_inj hinj]
  let lift : LinearMap.range L →ₗ[ℝ] V := E.symm.toLinearMap
  let e := fun i => incl (lift (b i))
  have ha (x) : linearTest e x = incl (lift (∑ i, x i • b i)) := by
    simp only [linearTest,e,map_sum,map_smul]
  refine ⟨⟨e,fun x => ?_,fun x => ?_⟩⟩
  · rw [ha,← Shell.value_mass (Subset.rfl)]
    have hval (z) : Shell.valueMap G G (incl (lift z)) = z.val :=
      congrArg Subtype.val (E.apply_symm_apply z)
    rw [hval, Submodule.norm_coe, ← real_inner_self_eq_norm_sq,b.orthonormal.inner_sum]
    simp [sq]
  · rw [ha]
    exact hcost _ (lift _).property

def sumSq (x : Block n) := ∑ i, ‖x i‖^2

theorem sumSq_nonneg (x : Block n) : 0 ≤ sumSq x := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem sumSq_zero {x : Block n} (hx : sumSq x = 0) : x = 0 := by
  funext i
  have h := Finset.single_le_sum (s := Finset.univ) (f := fun i => ‖x i‖^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  change ‖x i‖^2 ≤ sumSq x at h
  rw [hx] at h
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg (x i)])

def testC (u v : testFunctions G) (y : X d) : ℂ := valC u y + Complex.I * valC v y

theorem testC_norm (u v : testFunctions G) (y : X d) :
    ‖testC u v y‖^2 = u.val y ^ 2 + v.val y ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [testC,valC,sq]

theorem mass_testC (u v : testFunctions G) :
    (∫ y, ‖testC u v y‖^2) = mass u.val + mass v.val := by
  have hi (w : testFunctions G) : Integrable (fun y => w.val y ^ 2) :=
    (w.property.1.continuous.memLp_of_hasCompactSupport (p := 2) w.property.2.1).integrable_sq
  simp_rw [testC_norm]
  exact integral_add (hi u) (hi v)

def uRe (e : Fin n → testFunctions G) (x : Block n) := linearTest e (fun i => (x i).re)
def uIm (e : Fin n → testFunctions G) (x : Block n) := linearTest e (fun i => (x i).im)

theorem BasisTests.mass (B : BasisTests G W η n) (x : Block n) :
    (∫ y, ‖testC (uRe B.e x) (uIm B.e x) y‖^2) = sumSq x := by
  rw [mass_testC,uRe,uIm,B.normalized,B.normalized,← Finset.sum_add_distrib]
  simp only [sumSq,← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  simp only [sq]

theorem linear_val (e : Fin n → testFunctions G) (x : Fin n → ℝ) (y : X d) :
    (linearTest e x).val y = ∑ i, x i * (e i).val y := by
  simp [linearTest, Finset.sum_apply]

theorem testC_expansion (e : Fin n → testFunctions G) (x : Block n) (y : X d) :
    testC (uRe e x) (uIm e x) y = ∑ i, x i * valC (e i) y := by
  unfold testC valC uRe uIm
  rw [linear_val,linear_val,Complex.ofReal_sum,Complex.ofReal_sum,
    Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.ofReal_mul,Complex.ofReal_mul,← mul_assoc,← add_mul,mul_comm Complex.I,
    Complex.re_add_im]

end Packing.RepeatedTrials
