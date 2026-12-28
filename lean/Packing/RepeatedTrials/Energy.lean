-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Repeated Fourier trials for the cube estimate in section 3.
module
public import Packing.Core
public import Packing.RepeatedTrials.Basis

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ComplexConjugate InnerProductSpace
namespace Packing.RepeatedTrials
open Classical Stability
variable {d n k r : ℕ} {R b A δ M : ℝ}

open HeatDomain (testFunctions mass energy)
open scoped ContDiff
variable {G : Set (X d)}

def partialTest (u : testFunctions G) (i : Fin d) : testFunctions G :=
  ⟨fun x => fderiv ℝ u.val x (EuclideanSpace.single i 1),
   (u.property.1.fderiv_right (by simp)).clm_apply contDiff_const,
   u.property.2.1.fderiv_apply ℝ _,(tsupport_fderiv_apply_subset ℝ _).trans u.property.2.2⟩

theorem sum_energy (u : testFunctions G) :
    (∑ i, mass (partialTest u i).val) = energy u.val := by
  have hi (a : testFunctions G) : Integrable (fun y => a.val y ^ 2) :=
    (a.property.1.continuous.memLp_of_hasCompactSupport (p := 2) a.property.2.1).integrable_sq
  exact (integral_finsetSum _ (fun i _ => hi (partialTest u i))).symm

theorem grad_mode (R : ℝ) (p : Lattice d) (i : Fin d) (x : X d) :
    Shell.testGrad (PeriodicField.mode R p) x i =
      PeriodicField.mode R p x * (-Complex.I * (wave R p i : ℂ)) := by
  let A : X d →L[ℝ] ℂ := -Complex.I • (Complex.ofRealCLM.comp (innerSL ℝ (wave R p)))
  have he : PeriodicField.mode R p = fun y => Complex.exp (A y) := by
    funext y
    simp [A,PeriodicField.mode,Filler.wave,frequency_eq]
  have h : HasFDerivAt (PeriodicField.mode R p) (PeriodicField.mode R p x • A) x := by
    rw [he]
    exact A.hasFDerivAt.cexp
  simp [Shell.testGrad,h.fderiv,A,EuclideanSpace.inner_single_right]

theorem grad_moment (R : ℝ) (p : Lattice d) (i : Fin d) (u : testFunctions G) :
    PeriodicField.moment R (valC (partialTest u i)) p =
      Complex.I * (wave R p i : ℂ) * PeriodicField.moment R (valC u) p := by
  have h := Shell.scalar_ibp (subset_univ G) i u (φ := PeriodicField.mode R p)
    ((mode_smooth R p).of_le (by simp))
  rw [setIntegral_univ,setIntegral_univ] at h
  change (∫ x, PeriodicField.mode R p x * Shell.realGrad u x i) = _
  rw [h]
  simp_rw [grad_mode]
  unfold PeriodicField.moment valC
  rw [← integral_neg, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  ring

theorem split_moment (R : ℝ) (p : Lattice d) (u v : testFunctions G) :
    PeriodicField.moment R (testC u v) p = PeriodicField.moment R (valC u) p +
      Complex.I * PeriodicField.moment R (valC v) p := by
  unfold PeriodicField.moment
  rw [← integral_const_mul, ← integral_add (int_mode R p u) ((int_mode R p v).const_mul _)]
  apply integral_congr_ae
  filter_upwards with x
  unfold testC
  ring

theorem derivative_coeff (R : ℝ) (p : Lattice d) (i : Fin d) (u v : testFunctions G) :
    PeriodicField.average R (testC (partialTest u i) (partialTest v i)) p =
      Complex.I * (wave R p i : ℂ) * PeriodicField.average R (testC u v) p := by
  unfold PeriodicField.average
  rw [split_moment,split_moment,grad_moment,grad_moment]
  ring

theorem testC_cont (u v : testFunctions G) : Continuous (testC u v) :=
  u.property.1.continuous.ofReal.add (continuous_const.mul v.property.1.continuous.ofReal)

theorem testC_mem (u v : testFunctions G) : MemLp (testC u v) 2 :=
  (mem_val u).add ((mem_val v).const_mul Complex.I)

theorem testC_sup (u v : testFunctions G) : Function.support (testC u v) ⊆ G := by
  intro x hx
  by_contra h
  have hz (a : testFunctions G) : valC a x = 0 := by by_contra he; exact h (sup_val a he)
  exact hx (by simp [testC,hz])

theorem fourier_energy (hR : 0 < R) (hG : G ⊆ cube d R) (u v : testFunctions G)
    (I : Finset (Lattice d)) :
    ∑ p ∈ I, ‖wave R p‖^2 * ‖PeriodicField.average R (testC u v) p‖^2 ≤
      (R^d)⁻¹ * (energy u.val + energy v.val) := by
  have hh (i : Fin d) := sum_le_hasSum I (fun _ _ => sq_nonneg _)
    (PeriodicField.hasSum_energy hR (testC_mem (partialTest u i) (partialTest v i))
      ((testC_sup _ _).trans hG))
  have hi := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hh i)
  simp only [derivative_coeff,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,mul_pow,
    mass_testC] at hi
  rw [Finset.sum_comm,← Finset.mul_sum,Finset.sum_add_distrib,sum_energy,sum_energy] at hi
  simp_rw [← Finset.sum_mul] at hi
  simp_rw [EuclideanSpace.norm_sq_eq]
  exact hi

/-- Fourier coefficients of the complexification of the real smooth core. -/
def coeffMap (R : ℝ) (e : Fin n → testFunctions G) :
    Block n →ₗ[ℂ] (Lattice d → ℂ) where
  toFun x p := ∑ i, x i * PeriodicField.average R (valC (e i)) p
  map_add' := by intros; ext p : 1; simp [add_mul,Finset.sum_add_distrib]
  map_smul' := by intros; ext p : 1; simp [Finset.mul_sum,mul_assoc]

theorem coeff_eq (R : ℝ) (e : Fin n → testFunctions G) (x : Block n) :
    coeffMap R e x = PeriodicField.average R (testC (uRe e x) (uIm e x)) := by
  funext p
  change ∑ i, x i * PeriodicField.average R (valC (e i)) p = _
  unfold PeriodicField.average PeriodicField.moment
  simp_rw [testC_expansion,Finset.mul_sum]
  have hi (i : Fin n) :
      Integrable (fun y => PeriodicField.mode R p y * (x i * valC (e i) y)) := by
    simp_rw [mul_left_comm (PeriodicField.mode R p _) (x i)]
    exact (int_mode R p (e i)).const_mul _
  rw [integral_finsetSum _ (fun i _ => hi i),Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp_rw [mul_left_comm (PeriodicField.mode R p _) (x i)]
  rw [integral_const_mul,mul_left_comm]

end Packing.RepeatedTrials
