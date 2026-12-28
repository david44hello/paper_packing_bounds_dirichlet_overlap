-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Repeated Fourier trials for the cube estimate in section 3.
module
public import Packing.Core
public import Packing.RepeatedTrials.Uniform

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ComplexConjugate InnerProductSpace
namespace Packing.RepeatedTrials
open Classical Stability
variable {d n k r : ℕ} {R b A δ M : ℝ}

open GramFactor Stability.Fourier
variable {G : Set (X d)} {W : X d → ℝ} {η : ℝ}

/-- A finite Fourier projection with coefficients in the probability convention. -/
def fourierPoly (R : ℝ) (I : Finset (Lattice d)) (a : Lattice d → ℂ) :=
  poly R (fun _ => 1) (embed I a)

theorem fourierPoly_eq (R : ℝ) (I : Finset (Lattice d)) (a : Lattice d → ℂ) (x : X d) :
    fourierPoly R I a x = ∑ p ∈ I, a p * character R p x := by
  simp only [fourierPoly,poly_embed,Complex.ofReal_one,one_mul,smul_eq_mul]

theorem poly_cont (R : ℝ) (I : Finset (Lattice d)) (a : Lattice d → ℂ) :
    Continuous (fourierPoly R I a) := by
  simp_rw [show fourierPoly R I a = _ from funext (fourierPoly_eq R I a)]
  fun_prop

theorem phys_mass (hR : 0 < R) (I : Finset (Lattice d)) (a : Lattice d → ℂ) :
    (∫ x in cube d R, ‖fourierPoly R I a x‖^2) = projMass I a * R^d := by
  simp_rw [fourierPoly_eq]
  exact integral_energy I hR a

theorem phys_cross (hR : 0 < R) (hG : G ⊆ cube d R)
    (u v : HeatDomain.testFunctions G) (I : Finset (Lattice d)) :
    let a := PeriodicField.average R (testC u v)
    (∫ x in cube d R, conj (fourierPoly R I a x) * testC u v x) =
      ((projMass I a * R^d : ℝ) : ℂ) := by
  intro a
  simp_rw [fourierPoly_eq,map_sum,Finset.sum_mul]
  have hi (p : Lattice d) :
      Integrable (fun x => conj (a p * character R p x) * testC u v x)
        (volume.restrict (cube d R)) := integrable_cell
      ((continuous_const.mul (character_continuous R p)).star.mul (testC_cont u v))
  rw [integral_finsetSum _ (fun p _ => hi p),projMass,Finset.sum_mul,Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp_rw [map_mul,mul_assoc]
  rw [integral_const_mul,setIntegral_eq_integral_of_forall_compl_eq_zero]
  · have he : (∫ x, conj (character R p x) * testC u v x) =
        ((R^d : ℝ) : ℂ) * a p := by
      unfold a PeriodicField.average PeriodicField.moment
      rw [mul_inv_cancel_left₀ (by positivity)]
      simp_rw [mode_eq]
    rw [he, mul_left_comm, Complex.conj_mul', Complex.ofReal_mul,Complex.ofReal_pow,
      Complex.ofReal_pow,mul_comm]
  · intro x hx
    have hz : testC u v x = 0 := by
      by_contra h
      exact hx (hG (testC_sup u v h))
    simp [hz]

theorem phys_error (hR : 0 < R) (hG : G ⊆ cube d R)
    (u v : HeatDomain.testFunctions G) (I : Finset (Lattice d)) :
    let a := PeriodicField.average R (testC u v)
    (∫ x in cube d R, ‖fourierPoly R I a x - testC u v x‖^2) =
      (∫ x, ‖testC u v x‖^2) - projMass I a * R^d := by
  intro a
  let p := fourierPoly R I a
  let t := testC u v
  have hi : Integrable (fun x => conj (p x) * t x) (volume.restrict (cube d R)) :=
    integrable_cell ((poly_cont R I a).star.mul (testC_cont u v))
  have hr : Integrable (fun x => (conj (p x) * t x).re) (volume.restrict (cube d R)) := hi.re
  have he : (∫ x in cube d R, (conj (p x) * t x).re) = projMass I a * R^d :=
    (integral_re hi).trans ((congrArg Complex.re (phys_cross hR hG u v I)).trans
      (Complex.ofReal_re _))
  have hp : Integrable (fun x => ‖p x‖^2) (volume.restrict (cube d R)) :=
    integrable_cell ((poly_cont R I a).norm.pow 2)
  have ht : Integrable (fun x => ‖t x‖^2) (volume.restrict (cube d R)) :=
    integrable_cell ((testC_cont u v).norm.pow 2)
  have ht' : (∫ x in cube d R, ‖t x‖^2) = ∫ x, ‖t x‖^2 := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => ?_)
    have hz : testC u v x = 0 := by by_contra h; exact hx (hG (testC_sup u v h))
    simp [t,hz]
  have hn (x) : ‖p x - t x‖^2 = ‖p x‖^2 - 2 * (conj (p x) * t x).re + ‖t x‖^2 := by
    rw [@norm_sub_sq ℂ,RCLike.inner_apply']
    rfl
  change (∫ x in cube d R, ‖p x - t x‖^2) = (∫ x, ‖t x‖^2) - _
  simp_rw [hn]
  have hsub : Integrable (fun x => ‖p x‖^2 - 2 * (conj (p x) * t x).re)
      (volume.restrict (cube d R)) := hp.sub (hr.const_mul 2)
  rw [integral_add hsub ht, integral_sub hp (hr.const_mul 2),
    integral_const_mul,he,ht']
  unfold p
  rw [phys_mass hR]
  ring

theorem mass_errors (hR : 0 < R) (hG : G ⊆ cube d R) (B : BasisTests G W η n)
    (I : Finset (Lattice d)) {ρ : ℝ} (hρ : ρ ≤ 1/2)
    (x : Block n)
    (hi : (R^d)⁻¹ * sumSq x - projMass I (coeffMap R B.e x) ≤ ρ * ((R^d)⁻¹ * sumSq x)) :
    let a := coeffMap R B.e x
    let u := testC (uRe B.e x) (uIm B.e x)
    sumSq x - projMass I a * R^d ≤ ρ * sumSq x ∧
    sumSq x / 2 ≤ projMass I a * R^d ∧
    (∫ y in cube d R, ‖fourierPoly R I a y - u y‖^2) ≤ ρ * sumSq x := by
  intro a u
  have hm : sumSq x - projMass I a * R^d ≤ ρ * sumSq x := by
    have hh := mul_le_mul_of_nonneg_right hi (pow_pos hR d).le
    rw [sub_mul,inv_mul_eq_div,mul_assoc ρ,div_mul_cancel₀ _ (pow_pos hR d).ne'] at hh
    exact hh
  refine ⟨hm,by linarith only [hm,mul_le_mul_of_nonneg_right hρ (sumSq_nonneg x)],?_⟩
  unfold u a
  rw [coeff_eq,phys_error hR hG,B.mass]
  unfold a at hm
  rwa [coeff_eq] at hm

end Packing.RepeatedTrials
