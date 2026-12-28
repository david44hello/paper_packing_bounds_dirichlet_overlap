-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Identify the weighted test submodule and prove disjointness of its quadratic forms.
module
public import Packing.Core
public import Packing.LowerTrials.TestFourier
public import Packing.LowerTrials.Assemble

@[expose] public noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace Packing.LowerTrials
open Filler
variable {d n K J a : ℕ} {R t γ b A C : ℝ} {Z : Cell d}

open RepeatedTrials HeatDomain
variable {U V : Set (X d)} {u v : Coeff d} {W : Density d A}

def tests (hR : 0 < R) (hs : U ⊆ cube d R) : Submodule ℂ (Coeff d) where
  carrier := {u | Test R U u}
  zero_mem' := by
    apply (test_iff hR hs).mpr
    refine ⟨0,0,?_⟩
    rw [map_zero,map_zero]
    filter_upwards with x
    simp [testC,valC]
  add_mem' := by
    intro u v hu hv
    obtain ⟨a,b,ha⟩ := (test_iff hR hs).mp hu
    obtain ⟨c,e,hc⟩ := (test_iff hR hs).mp hv
    apply (test_iff hR hs).mpr
    refine ⟨a+c,b+e,?_⟩
    rw [map_add,map_add]
    filter_upwards [ha,hc,Lp.coeFn_add (synthL d hR (down R u)) (synthL d hR (down R v))]
      with x hx hy hz
    rw [hz, Pi.add_apply,hx,hy]
    simp [testC,valC]
    ring
  smul_mem' := by
    intro c u hu
    obtain ⟨a,b,ha⟩ := (test_iff hR hs).mp hu
    apply (test_iff hR hs).mpr
    refine ⟨c.re • a - c.im • b,c.re • b + c.im • a,?_⟩
    rw [map_smul,map_smul]
    filter_upwards [ha,Lp.coeFn_smul c (synthL d hR (down R u))] with x hx hy
    rw [hy, Pi.smul_apply, hx]
    apply Complex.ext <;> simp [testC,valC, Complex.mul_re,Complex.mul_im]

theorem test_norm (hR : 0 < R) (hs : U ⊆ cube d R) (a b : testFunctions U)
    (he : ∀ p, down R u p = coeff R a b p) :
    ‖down R u‖ ^ 2 = mass a.val + mass b.val ∧
    ‖u‖ ^ 2 = mass a.val + mass b.val + (energy a.val + energy b.val) := by
  constructor
  · exact (parseval _).unique ((coeff_mass hR hs a b).congr_fun fun p => by rw [he])
  · exact (parseval _).unique ((coeff_total hR hs a b).congr_fun fun p => by
      rw [← he,up_sq])

theorem test_cost (hR : 0 < R) (hs : U ⊆ cube d R) (a b : testFunctions U)
    (he : ∀ p, down R u p = coeff R a b p) (W : Density d A) :
    cost W hR (down R u) = (∫ x, W.val x * a.val x ^ 2) + ∫ x, W.val x * b.val x ^ 2 := by
  rw [cost,synthesis_test hR hs a b he,
    ← integral_add (val_int (W := W) a.property) (val_int (W := W) b.property)]
  apply integral_congr_ae
  filter_upwards [(testC_mem a b).coeFn_toLp] with x hx
  rw [W.sq,hx,testC_norm,mul_add]

theorem core_pair (hR : 0 < R) (hU : U ⊆ cube d R) (hV : V ⊆ cube d R)
    (hd : Disjoint U V) (hu : Test R U u) (hv : Test R V v) :
    ⟪down R u, down R v⟫_ℂ = 0 ∧ ‖u+v‖^2 = ‖u‖^2 + ‖v‖^2 := by
  obtain ⟨a,ha,b,hb,he⟩ := hu
  obtain ⟨f,hf,g,hg,hk⟩ := hv
  let a' : testFunctions U := ⟨a,ha⟩
  let b' : testFunctions U := ⟨b,hb⟩
  let f' : testFunctions V := ⟨f,hf⟩
  let g' : testFunctions V := ⟨g,hg⟩
  have h1 := synthesis_test hR hU a' b' he
  have h2 := synthesis_test hR hV f' g' hk
  constructor
  · rw [← (synthL d hR).inner_map_map, h1,h2,L2.inner_def]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [(testC_mem a' b').coeFn_toLp,(testC_mem f' g').coeFn_toLp] with x hx hy
    rw [hx,hy]
    by_cases h : x ∈ U
    · rw [show testC f' g' x = 0 from Function.notMem_support.mp
        (mt (@testC_sup _ _ f' g' x) (disjoint_left.mp hd h)),inner_zero_right]
      rfl
    · rw [show testC a' b' x = 0 from Function.notMem_support.mp
        (mt (@testC_sup _ _ a' b' x) h),inner_zero_left]
      rfl
  · let i := Submodule.inclusion (HeatDomain.testFunctions_mono (subset_union_left (s := U) (t := V)))
    let j := Submodule.inclusion (HeatDomain.testFunctions_mono (subset_union_right (s := U) (t := V)))
    let c := i a' + j f'
    let e := i b' + j g'
    have hel : synthL d hR (down R (u+v)) = (testC_mem c e).toLp _ := by
      rw [map_add,map_add,h1,h2]
      apply Lp.ext
      filter_upwards [Lp.coeFn_add ((testC_mem a' b').toLp _) ((testC_mem f' g').toLp _),
        (testC_mem a' b').coeFn_toLp,(testC_mem f' g').coeFn_toLp,(testC_mem c e).coeFn_toLp]
        with x hx hy hz hw
      rw [hx,Pi.add_apply,hy,hz,hw]
      change testC a' b' x + testC f' g' x =
        (((a x + f x : ℝ) : ℂ) + Complex.I * ((b x + g x : ℝ) : ℂ))
      simp [testC,valC,a',b',f',g']
      ring
    have hc : ∀ p, down R (u+v) p = coeff R c e p := by
      intro p
      rw [← synth_inner hR,hel,coeff_inner]
    rw [(test_norm hR (union_subset hU hV) c e hc).2,
      (test_norm hR hU a' b' he).2,(test_norm hR hV f' g' hk).2]
    change mass (a+f) + mass (b+g) + (energy (a+f) + energy (b+g)) =
      mass a + mass b + (energy a + energy b) + (mass f + mass g + (energy f + energy g))
    rw [Stability.mass_add hd ha hf, Stability.mass_add hd hb hg, Stability.energy_add hd ha hf,
      Stability.energy_add hd hb hg]
    ring

end Packing.LowerTrials
