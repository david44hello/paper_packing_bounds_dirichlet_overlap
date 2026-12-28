-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.20 - Extend the compact test identity and the vertical coefficient formula by graph closure.
module
public import Packing.Core
public import Packing.TensorModes.Derivative

@[expose] public noncomputable section
open MeasureTheory Set Filter
open scoped InnerProductSpace ComplexConjugate Topology ContDiff ENNReal
namespace Packing.TensorModes
open Packing.Product
variable {n r : ℕ}

attribute [local instance] torVol torProb

variable (P : Drum n r)

open HeatDomain

theorem test_integral (θ : Torus r) (a : Mode r) (u v : Tests P) :
    ⟪basis P θ a, value P u v⟫_ℂ =
      ((∫ x, (testPart P θ a u v Complex.reCLM).val x : ℝ) : ℂ) +
        Complex.I * ((∫ x, (testPart P θ a u v Complex.imCLM).val x : ℝ) : ℂ) := by
  have ht := (test_smooth P θ a u v).continuous.integrable_of_hasCompactSupport
    (test_compact P θ a u v) (μ := volume)
  have he : ⟪basis P θ a, value P u v⟫_ℂ = ∫ x, test P θ a u v x := by
    rw [L2.inner_def]
    refine Eq.trans (b := ∫ x in rect P, test P θ a u v x) (integral_congr_ae ?_) ?_
    · filter_upwards [basis_ae P θ a,value_ae P u v] with x hx hv
      rw [RCLike.inner_apply',hx,hv]
      rfl
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    exact image_eq_zero_of_notMem_tsupport fun h => hx (sub_rect P
      ((union_subset u.property.2.2 v.property.2.2) (test_support P θ a u v h)))
  rw [he]
  change _ = ((∫ x, (test P θ a u v x).re : ℝ) : ℂ) +
    Complex.I * ((∫ x, (test P θ a u v x).im : ℝ) : ℂ)
  have hr : (∫ x, (test P θ a u v x).re) = (∫ x, test P θ a u v x).re := integral_re ht
  have hi : (∫ x, (test P θ a u v x).im) = (∫ x, test P θ a u v x).im := integral_im ht
  rw [hr,hi,mul_comm]
  exact (Complex.re_add_im _).symm

theorem test_action (θ : Torus r) (a : Mode r) (u v : Tests P)
    (L : ℂ →L[ℝ] ℝ) :
    assemble P L (action P θ a (raw P (value P u v) (gradient P u v))) =
      gradientMap n r P.F (testPart P θ a u v L) := by
  apply Lp.ext
  filter_upwards [assemble_ae P L (action P θ a (raw P (value P u v) (gradient P u v))),
    Product.grad_ae (testPart P θ a u v L),ae_mono (Measure.restrict_mono (sub_rect P) le_rfl)
      (ae_all_iff.mpr (test_dy P θ a u v))] with x hx hy hz
  ext j
  rw [hx,hz,hy]
  exact (testPart_deriv P θ a u v L x j).symm

theorem compact_graph (θ : Torus r) (a : Mode r) (u v : Tests P) :
    (pair P (action P θ a (raw P (value P u v) (gradient P u v))),
        ⟪basis P θ a,value P u v⟫_ℂ) ∈ testGraph P := by
  refine ⟨testPart P θ a u v Complex.reCLM,testPart P θ a u v Complex.imCLM,
    Prod.ext (Prod.ext (test_action P θ a u v _) (test_action P θ a u v _))
      (test_integral P θ a u v)⟩

theorem int_deriv_zero (w : Tests P) (j : Fin r) :
    (∫ x in rect P, ((fderiv ℝ w.val x (unitY n j) : ℝ) : ℂ)) = 0 := by
  have h := Shell.scalar_ibp (sub_rect P) (Fin.natAdd n j) w
    (φ := fun _ => 1) contDiff_const
  simpa [Shell.testGrad, Shell.realGrad,unitY] using h

theorem compact_vertical (θ : Torus r) (a : Mode r) (u v : Tests P) (j : Fin r) :
    ⟪basis P θ a,component P (Fin.natAdd n j) (gradient P u v)⟫_ℂ =
      rate P θ a j * ⟪basis P θ a,value P u v⟫_ℂ := by
  let w := raw P (value P u v) (gradient P u v)
  let y := action P θ a w j
  have := Shell.finite_restrict (rect_bound P)
  have hi : IntegrableOn y (rect P) := (Lp.memLp y).integrable (by norm_num)
  have hL (L : ℂ →L[ℝ] ℝ) : L (∫ x in rect P, y x) = 0 := by
    have h0 := int_deriv_zero P (testPart P θ a u v L) j
    rw [integral_complex_ofReal, Complex.ofReal_eq_zero] at h0
    refine Eq.trans ?_ h0
    rw [← L.integral_comp_comm hi]
    apply integral_congr_ae
    filter_upwards [test_dy P θ a u v j] with x hx
    exact (congrArg L hx).trans (testPart_deriv P θ a u v L x j).symm
  have he : (∫ x in rect P, y x) = 0 := Complex.ext (hL Complex.reCLM) (hL Complex.imCLM)
  rw [show y = action P θ a w j from rfl,action_integral] at he
  exact sub_eq_zero.mp he

set_option maxHeartbeats 600000 in
theorem graph_properties (θ : Torus r) (a : Mode r) {f : H P} {g : G P}
    (h : (f,g) ∈ Shell.graph P.F (rect P)) :
    (pair P (action P θ a (raw P f g)),⟪basis P θ a,f⟫_ℂ) ∈ closure (testGraph P) ∧
    ∀ j, ⟪basis P θ a,component P (Fin.natAdd n j) g⟫_ℂ =
      rate P θ a j * ⟪basis P θ a,f⟫_ℂ := by
  let R := fun z : Shell.Pair (rect P) => raw P z.1 z.2
  have hr : Continuous R := by unfold R raw; fun_prop
  let B := fun z : Shell.Pair (rect P) =>
    (pair P (action P θ a (R z)),⟪basis P θ a,z.1⟫_ℂ)
  have hb : Continuous B :=
    ((pair_cont P).comp ((action P θ a).continuous.comp hr)).prodMk (by fun_prop)
  constructor
  · have hc : IsClosed (B ⁻¹' closure (testGraph P)) := isClosed_closure.preimage hb
    change (f,g) ∈ B ⁻¹' closure (testGraph P)
    refine closure_minimal (s := (Submodule.span ℂ (range (Shell.pairOf P.F (rect P))) :
      Set (Shell.Pair (rect P)))) ?_ hc h
    intro z hz
    obtain ⟨u,v,rfl⟩ := Shell.span_pair_decompose _ hz
    exact subset_closure (compact_graph P θ a u v)
  intro j
  have hc : IsClosed {z : Shell.Pair (rect P) |
      ⟪basis P θ a,component P (Fin.natAdd n j) z.2⟫_ℂ =
      rate P θ a j * ⟪basis P θ a,z.1⟫_ℂ} :=
    isClosed_eq (by fun_prop) (by fun_prop)
  refine closure_minimal (s := (Submodule.span ℂ (range (Shell.pairOf P.F (rect P))) :
    Set (Shell.Pair (rect P)))) ?_ hc h
  intro z hz
  obtain ⟨u,v,rfl⟩ := Shell.span_pair_decompose _ hz
  exact compact_vertical P θ a u v j

end Packing.TensorModes
