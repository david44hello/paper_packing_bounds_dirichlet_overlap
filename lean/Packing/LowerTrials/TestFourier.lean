-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Match unitary test coefficients, energy and physical synthesis with the common Fourier lemmas.
module
public import Packing.Core
public import Packing.LowerTrials.Graph
public import Packing.LowerTrials.Synthesis
public import Packing.RepeatedTrials.Energy

@[expose] public noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace Packing.LowerTrials
open Filler
variable {d n K J a : ℕ} {R t γ b A C : ℝ} {Z : Cell d}

open RepeatedTrials HeatDomain
variable {U : Set (X d)} {u : Coeff d}

theorem coeff_scaled (hR : 0 < R) (hs : U ⊆ cube d R)
    (a b : testFunctions U) (p : Lattice d) :
    coeff R a.val b.val p = (Real.sqrt (R^d) : ℂ) * PeriodicField.average R (testC a b) p := by
  have he : (∫ x in cube d R, ((a.val x : ℂ) + Complex.I * b.val x) *
      wave (-⟪frequency R p,x⟫_ℝ)) = PeriodicField.moment R (testC a b) p := by
    unfold PeriodicField.moment
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := cube d R)
      (f := fun x => PeriodicField.mode R p x * testC a b x) (μ := volume)]
    · apply integral_congr_ae
      filter_upwards with x
      exact mul_comm (testC a b x) (PeriodicField.mode R p x)
    intro x hx
    have hz : testC a b x = 0 := Function.notMem_support.mp
      (mt (fun h => hs (testC_sup a b h)) hx)
    rw [hz,mul_zero]
  rw [coeff,he,PeriodicField.average]
  have hp : (Real.sqrt (R^d) : ℂ) ≠ 0 := by positivity
  have he' : (Real.sqrt (R^d) : ℂ)^2 = ((R^d : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow,Real.sq_sqrt (by positivity)]
  rw [← he']
  field_simp

theorem coeff_mass (hR : 0 < R) (hs : U ⊆ cube d R) (a b : testFunctions U) :
    HasSum (fun p => ‖coeff R a.val b.val p‖^2) (mass a.val + mass b.val) := by
  have h := (PeriodicField.hasSum_energy hR (testC_mem a b)
    ((testC_sup a b).trans hs)).mul_left (R^d)
  rw [mass_testC, mul_inv_cancel_left₀ (by positivity)] at h
  refine h.congr_fun fun p => ?_
  rw [coeff_scaled hR hs, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
    sq_abs, Real.sq_sqrt (by positivity)]

theorem coeff_kinetic (hR : 0 < R) (hs : U ⊆ cube d R) (a b : testFunctions U) :
    HasSum (fun p => ‖frequency R p‖ ^ 2 * ‖coeff R a.val b.val p‖^2)
      (energy a.val + energy b.val) := by
  have h := hasSum_sum (s := Finset.univ) fun i _ =>
    coeff_mass hR hs (partialTest a i) (partialTest b i)
  rw [Finset.sum_add_distrib, sum_energy, sum_energy] at h
  refine h.congr_fun fun p => ?_
  simp only [coeff_scaled hR hs, derivative_coeff, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_real, mul_pow, RepeatedTrials.frequency_eq, EuclideanSpace.norm_sq_eq]
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem coeff_total (hR : 0 < R) (hs : U ⊆ cube d R) (a b : testFunctions U) :
    HasSum (fun p => (1 + ‖frequency R p‖ ^ 2) * ‖coeff R a.val b.val p‖ ^ 2)
      (mass a.val + mass b.val + (energy a.val + energy b.val)) := by
  refine ((coeff_mass hR hs a b).add (coeff_kinetic hR hs a b)).congr_fun fun p => ?_
  rw [add_mul, one_mul]

theorem coeff_inner (a b : testFunctions U) (p : Lattice d) :
    ⟪basisFn R p,(testC_mem a b).toLp _⟫_ℂ = coeff R a.val b.val p := by
  rw [L2.inner_def, coeff, ← integral_div, ← integral_indicator (cube_open d R).measurableSet]
  apply integral_congr_ae
  filter_upwards [basisFn_ae R p, (testC_mem a b).coeFn_toLp] with x hx hy
  rw [hx,hy]
  by_cases h : x ∈ cube d R
  · rw [indicator_of_mem h, indicator_of_mem h,RCLike.inner_apply,atom,phase_eq,
      map_div₀,Complex.conj_ofReal,← RepeatedTrials.mode_eq,← mul_div_assoc]
    rfl
  · simp [indicator_of_notMem h]

theorem synth_inner (hR : 0 < R) (v : Coeff d) (p : Lattice d) :
    ⟪basisFn R p, synthL d hR v⟫_ℂ = v p := by
  have he : basisFn R p = synthL d hR (lp.single 2 p 1) := by
    rw [synthL_single, one_smul]
  rw [he,LinearIsometry.inner_map_map,lp.inner_single_left]
  simp [RCLike.inner_apply]

theorem synthesis_test (hR : 0 < R) (hs : U ⊆ cube d R) (a b : testFunctions U)
    (hv : ∀ p, u p = coeff R a.val b.val p) :
    synthL d hR u = (testC_mem a b).toLp _ := by
  let v := (testC_mem a b).toLp _
  have orth (p) : ⟪basisFn R p,v - synthL d hR u⟫_ℂ = 0 := by
    rw [inner_sub_right, coeff_inner, synth_inner, hv, sub_self]
  have h : ⟪synthL d hR u, v - synthL d hR u⟫_ℂ = 0 := by
    have ht := ((synthL d hR).continuous.tendsto _).comp
      (lp.hasSum_single (by simp : (2:ℝ≥0∞) ≠ ∞) u)
    apply tendsto_nhds_unique (ht.inner (tendsto_const_nhds (x := v - synthL d hR u)))
    apply tendsto_const_nhds.congr'
    filter_upwards with I
    simp [Function.comp_apply,map_sum,synthL_single,sum_inner,inner_smul_left,orth]
  have he : ‖v‖ ^ 2 = ‖synthL d hR u‖ ^ 2 := by
    rw [LinearIsometry.norm_map, ← (parseval u).tsum_eq]
    simp_rw [hv, (coeff_mass hR hs a b).tsum_eq]
    exact (norm_toLp (testC_mem a b)).trans (mass_testC a b)
  have hs' := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h
  rw [add_sub_cancel] at hs'
  exact (sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith : ‖v - synthL d hR u‖ = 0))).symm

theorem test_iff (hR : 0 < R) (hs : U ⊆ cube d R) :
    Test R U u ↔ ∃ a b : testFunctions U, synthL d hR (down R u) =ᵐ[volume] testC a b := by
  constructor
  · rintro ⟨a,ha,b,hb,h⟩
    let v : testFunctions U := ⟨a,ha⟩
    let w : testFunctions U := ⟨b,hb⟩
    refine ⟨v,w,?_⟩
    rw [synthesis_test hR hs v w h]
    exact (testC_mem v w).coeFn_toLp
  rintro ⟨a,b,h⟩
  have he : synthL d hR (down R u) = (testC_mem a b).toLp _ :=
    Lp.ext (h.trans (testC_mem a b).coeFn_toLp.symm)
  refine ⟨a,a.property,b,b.property,fun p => ?_⟩
  rw [← synth_inner hR,he,coeff_inner]

end Packing.LowerTrials
