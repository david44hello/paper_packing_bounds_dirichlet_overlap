-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Repeated Fourier trials for the cube estimate in section 3.
module
public import Packing.Core
public import Packing.RepeatedTrials.Projection

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ComplexConjugate InnerProductSpace
namespace Packing.RepeatedTrials
open Classical Stability
variable {d n k r : ℕ} {R b A δ M : ℝ}

open GramFactor Stability.Fourier
variable {G : Set (X d)} {W : X d → ℝ} {η ρ : ℝ}

theorem scalar_compare (hη : 0 < η) {w : ℝ} (hw : w ∈ Icc 0 M) (p u : ℂ) :
    w * ‖u‖^2 ≤ w * ‖p‖^2 + (η * ‖u‖^2 + M^2 / η * ‖p-u‖^2) := by
  have ha : ‖u‖^2 - ‖p‖^2 ≤ 2 * ‖u‖ * ‖p-u‖ := by
    have hh : ‖u‖ - ‖p-u‖ ≤ ‖p‖ := by
      linarith [norm_sub_norm_le p u,neg_le_abs (‖p‖-‖u‖),abs_norm_sub_norm_le p u]
    nlinarith [mul_le_mul_of_nonneg_left hh (norm_nonneg u),sq_nonneg (‖p‖-‖u‖)]
  have h1 := (mul_le_mul_of_nonneg_left ha hw.1).trans (mul_le_mul_of_nonneg_right
    hw.2 (by positivity))
  have h2 : M * (2 * ‖u‖ * ‖p-u‖) ≤ η * ‖u‖^2 + M^2 / η * ‖p-u‖^2 := by
    field_simp
    nlinarith only [sq_nonneg (η * ‖u‖ - M * ‖p-u‖)]
  linarith only [h1,h2]

theorem test_cost (hW : Potential (cube d R) W M)
    {u : X d → ℂ} (hu : Continuous u) :
    Integrable (fun x => W x * ‖u x‖^2) (volume.restrict (cube d R)) := by
  exact (integrable_cell (g := fun x => ‖u x‖^2) (hu.norm.pow 2)).bdd_mul hW.1
    (c := M) (hW.2.mono (fun x hx => by
      rw [Real.norm_eq_abs,abs_of_nonneg hx.1]; exact hx.2))

theorem testC_mass_cell (u v : HeatDomain.testFunctions G) (hG : G ⊆ cube d R) :
    (∫ x in cube d R, ‖testC u v x‖^2) = ∫ x, ‖testC u v x‖^2 := by
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
  have hz : testC u v x = 0 := by by_contra h; exact hx (hG (testC_sup u v h))
  simp [hz]

theorem potential_compare (hW : Potential (cube d R) W M)
    (hη : 0 < η) {p u : X d → ℂ} (hp : Continuous p) (hu : Continuous u) :
    (∫ x in cube d R, W x * ‖u x‖^2) ≤
      (∫ x in cube d R, W x * ‖p x‖^2) +
      (η * (∫ x in cube d R, ‖u x‖^2) +
        M^2 / η * (∫ x in cube d R, ‖p x - u x‖^2)) := by
  have hi : Integrable (fun x => ‖u x‖^2) (volume.restrict (cube d R)) :=
    integrable_cell (hu.norm.pow 2)
  have hj : Integrable (fun x => ‖p x - u x‖^2) (volume.restrict (cube d R)) :=
    integrable_cell ((hp.sub hu).norm.pow 2)
  have hij : Integrable (fun x => η * ‖u x‖^2 + M^2 / η * ‖p x - u x‖^2)
      (volume.restrict (cube d R)) := (hi.const_mul η).add (hj.const_mul _)
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hi.const_mul η)
    (hj.const_mul (M^2 / η)), ← integral_add (test_cost hW hp) hij]
  exact integral_mono_ae (test_cost hW hu)
    ((test_cost hW hp).add ((hi.const_mul η).add (hj.const_mul (M^2 / η))))
    (hW.2.mono fun x hx => scalar_compare hη hx (p x) (u x))

theorem collective_rayleigh (hW : Potential (cube d R) W M)
    (hG : G ⊆ cube d R) (B : BasisTests G W η n) (x : Block n) :
    let u := uRe B.e x
    let v := uIm B.e x
    HeatDomain.energy u.val + HeatDomain.energy v.val ≤
      (1 + η) * sumSq x + ∫ y in cube d R, W y * ‖testC u v y‖^2 := by
  intro u v
  have hm : (1+η)*sumSq x = (1+η)*(HeatDomain.mass u.val + HeatDomain.mass v.val) := by
    rw [← mass_testC]
    exact congrArg _ (B.mass x).symm
  have hh (a : HeatDomain.testFunctions G) :
      IntegrableOn (fun y => W y * a.val y ^ 2) G :=
    test_integrable ((potential_integrable hW (cube_bounded d R)).mono_set hG) a.property
  have he : (∫ y in cube d R, W y * ‖testC u v y‖^2) =
      (∫ y in G, W y * u.val y ^ 2) + (∫ y in G, W y * v.val y ^ 2) := by
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (cube_open d R).measurableSet hG]
    · simp_rw [testC_norm,mul_add]
      exact integral_add (hh u) (hh v)
    · intro y hy
      have hz : testC u v y = 0 := by by_contra h; exact hy.2 (testC_sup u v h)
      simp [hz]
  have hr := B.rayleigh (fun i => (x i).re)
  have hi := B.rayleigh (fun i => (x i).im)
  change HeatDomain.energy u.val - (∫ y in G, W y * u.val y ^ 2) ≤
    (1+η)*HeatDomain.mass u.val at hr
  change HeatDomain.energy v.val - (∫ y in G, W y * v.val y ^ 2) ≤
    (1+η)*HeatDomain.mass v.val at hi
  rw [he,hm]
  linarith only [hr,hi]

theorem retained_mass (hR : 0 < R) (hb : b ∈ Ioo (0 : ℝ) (1/8))
    (I : Finset (Lattice d)) (a : Lattice d → ℂ) (hr : retained R b (embed I a)) :
    floorMass b * (projMass I a * R^d) ≤ weightForm R b (embed I a) * R^d := by
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (pow_pos hR d).le
  unfold weightForm projMass
  rw [diagonal_form,Diagonal.form,Finset.mul_sum]
  refine Finset.sum_le_sum fun p hp => ?_
  by_cases h : a p = 0
  · simp [h]
  have hm : p ∈ (embed I a).support := by
    rw [Finsupp.mem_support_iff,embed_at _ hp]
    exact h
  exact mul_le_mul_of_nonneg_right (m_floor hb (hr p hm)) (sq_nonneg _)

theorem free_identity (I : Finset (Lattice d)) (a : Lattice d → ℂ) :
    freeForm R (embed I a) = (∑ p ∈ I, ‖wave R p‖^2 * ‖a p‖^2) - projMass I a := by
  unfold freeForm
  rw [diagonal_form]
  simp only [Diagonal.form,sub_mul,one_mul,Finset.sum_sub_distrib,projMass]

theorem cost_bound (hR : 0 < R) (hG : G ⊆ cube d R) (hW : Potential (cube d R) W M)
    (hη : 0 < η) (B : BasisTests G W η n) (x : Block n) (I : Finset (Lattice d))
    (hρ : ρ ≤ 1/2)
    (hi : (R^d)⁻¹ * sumSq x - projMass I (coeffMap R B.e x) ≤ ρ * ((R^d)⁻¹ * sumSq x)) :
    let a := coeffMap R B.e x
    (freeForm R (embed I a) - potentialForm R W (embed I a)) * R^d ≤
      (2*η + (1 + M^2/η)*ρ) * sumSq x := by
  intro a
  let u := uRe B.e x
  let v := uIm B.e x
  have hm := mass_errors hR hG B I hρ x hi
  have hpot := potential_compare hW hη (poly_cont R I a) (testC_cont u v)
  rw [testC_mass_cell u v hG,show (∫ y, ‖testC u v y‖^2) = sumSq x from B.mass x] at hpot
  have hh := collective_rayleigh hW hG B x
  have he : (∑ q ∈ I, ‖wave R q‖^2 * ‖a q‖^2) * R^d ≤
      HeatDomain.energy u.val + HeatDomain.energy v.val := by
    have he' := fourier_energy hR hG u v I
    rw [inv_mul_eq_div] at he'
    unfold a
    rw [coeff_eq]
    exact (le_div_iff₀ (pow_pos hR d)).mp he'
  have hpot' : potentialForm R W (embed I a) * R^d =
      (∫ y in cube d R, W y * ‖fourierPoly R I a y‖^2) := div_mul_cancel₀ _ (pow_pos hR d).ne'
  rw [sub_mul,hpot',free_identity,sub_mul]
  have ht := mul_le_mul_of_nonneg_left hm.2.2 (by positivity : 0 ≤ M^2/η)
  dsimp only at hh
  linarith only [hh,hpot,he,hm.1,ht]

end Packing.RepeatedTrials
