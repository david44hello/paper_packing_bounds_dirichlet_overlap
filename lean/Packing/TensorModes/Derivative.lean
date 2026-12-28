-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.20 - Differentiate compact trials times a conjugate mode using smoothness inside the base.
module
public import Packing.Core
public import Packing.TensorModes.Operator
public import Packing.TensorModes.Horizontal

@[expose] public noncomputable section
open MeasureTheory Set Filter
open scoped InnerProductSpace ComplexConjugate Topology ContDiff ENNReal
namespace Packing.TensorModes
open Packing.Product
variable {n r : ℕ}

attribute [local instance] torVol torProb

variable (P : Drum n r)

open HeatDomain

def unitY (n : ℕ) (j : Fin r) : X (n+r) := EuclideanSpace.single (Fin.natAdd n j) 1

theorem hor_unit (j : Fin r) : hor (unitY n j) = 0 := by
  ext i
  change unitY n j (Fin.castAdd r i) = 0
  simp [unitY,cross_ne i j]

theorem vert_unit (j : Fin r) : vert (unitY n j) = EuclideanSpace.single j 1 := by
  ext i
  change unitY n j (Fin.natAdd n i) = _
  simp [unitY]

theorem angle_unit (θ : Torus r) (a : Mode r) (j : Fin r) :
    angle P θ a.2 (unitY n j) = rate P θ a j := by
  rw [angle_apply,vert_unit,EuclideanSpace.inner_single_right]
  simp [rate,mul_assoc]

def baseShape (a : Mode r) (x : X n) : ℂ :=
  (amp P : ℂ) * (envelope P a.1 x : ℂ)

theorem shape_smooth (a : Mode r) {z : X (n+r)} (hz : z ∈ rect P) :
    ContDiffAt ℝ ∞ (baseShape P a) (headX P z) :=
  contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp _
    ((smooth_envelope P a.1).contDiffAt (P.baseOpen.mem_nhds hz.1)))

theorem shape_deriv (a : Mode r) {z : X (n+r)} (hz : z ∈ rect P) (j : Fin r) :
    fderiv ℝ (baseShape P a ∘ headX P) z (unitY n j) = 0 := by
  let A : X (n+r) →L[ℝ] X n := P.k • hor
  have ha : A (unitY n j) = 0 := by
    change P.k • hor (unitY n j) = 0
    rw [hor_unit,smul_zero]
  change fderiv ℝ (baseShape P a ∘ A) z _ = _
  have hd : DifferentiableAt ℝ (baseShape P a) (A z) :=
    (shape_smooth P a hz).differentiableAt (by simp)
  rw [fderiv_comp _ hd A.differentiableAt,ContinuousLinearMap.comp_apply,A.fderiv,ha,map_zero]

theorem plane_smooth (θ : Torus r) (a : Mode r) {z : X (n+r)} (hz : z ∈ rect P) :
    ContDiffAt ℝ ∞ (plane P θ a) z := by
  have hh : ContDiffAt ℝ ∞ (headX P) z :=
    (P.k • (hor : X (n+r) →L[ℝ] X n)).contDiff.contDiffAt
  exact ((shape_smooth P a hz).comp z hh).mul (by unfold carrier; fun_prop)

theorem plane_dy (θ : Torus r) (a : Mode r) {z : X (n+r)} (hz : z ∈ rect P) (j : Fin r) :
    fderiv ℝ (plane P θ a) z (unitY n j) = rate P θ a j * plane P θ a z := by
  let b := baseShape P a ∘ headX P
  have hb : DifferentiableAt ℝ b z :=
    ((shape_smooth P a hz).differentiableAt (by simp)).comp z
      (P.k • (hor : X (n+r) →L[ℝ] X n)).differentiableAt
  have hc : HasFDerivAt (carrier P θ a.2) (carrier P θ a.2 z • angle P θ a.2) z :=
    (angle P θ a.2).hasFDerivAt.cexp
  change fderiv ℝ (b * carrier P θ a.2) z _ = _ * (b z * carrier P θ a.2 z)
  rw [fderiv_mul hb hc.differentiableAt,hc.fderiv]
  change b z * (carrier P θ a.2 z * angle P θ a.2 (unitY n j)) +
    carrier P θ a.2 z * fderiv ℝ (baseShape P a ∘ headX P) z (unitY n j) = _
  rw [shape_deriv P a hz,angle_unit]
  ring

def conjPlane (θ : Torus r) (a : Mode r) := Complex.conjCLE.toContinuousLinearMap ∘ plane P θ a

theorem conjPlane_dy (θ : Torus r) (a : Mode r) {z : X (n+r)} (hz : z ∈ rect P)
    (j : Fin r) : fderiv ℝ (conjPlane P θ a) z (unitY n j) =
      -(rate P θ a j) * conj (plane P θ a z) := by
  rw [conjPlane,Complex.conjCLE.toContinuousLinearMap.fderiv_comp_left
    ((plane_smooth P θ a hz).differentiableAt (by simp)),ContinuousLinearMap.comp_apply,
    plane_dy P θ a hz]
  change conj (_ * _) = _
  simp [rate]

def combined (u v : Tests P) (z : X (n+r)) : ℂ :=
  (u.val z : ℂ) + Complex.I * v.val z

theorem combined_smooth (u v : Tests P) : ContDiff ℝ ∞ (combined P u v) :=
  (Complex.ofRealCLM.contDiff.comp u.property.1).add
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp v.property.1))

theorem combined_deriv (u v : Tests P) (z e : X (n+r)) :
    fderiv ℝ (combined P u v) z e = (fderiv ℝ u.val z e : ℂ) +
      Complex.I * (fderiv ℝ v.val z e : ℂ) := by
  have hd (w : Tests P) := Complex.ofRealCLM.hasFDerivAt.comp z
    ((w.property.1.differentiable (by simp)) z).hasFDerivAt
  have hh := (hd u).add ((hd v).const_mul Complex.I)
  exact congrArg (fun L : X (n+r) →L[ℝ] ℂ => L e) hh.fderiv

def test (θ : Torus r) (a : Mode r) (u v : Tests P) :=
  conjPlane P θ a * combined P u v

theorem test_support (θ : Torus r) (a : Mode r) (u v : Tests P) :
    tsupport (test P θ a u v) ⊆ tsupport u.val ∪ tsupport v.val := by
  apply closure_minimal _ (isClosed_tsupport _ |>.union (isClosed_tsupport _))
  intro x hx
  by_contra h
  simp only [mem_union,not_or] at h
  exact hx (by simp [test,combined,image_eq_zero_of_notMem_tsupport h.1,
    image_eq_zero_of_notMem_tsupport h.2])

theorem test_smooth (θ : Torus r) (a : Mode r) (u v : Tests P) :
    ContDiff ℝ ∞ (test P θ a u v) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases h : x ∈ tsupport (test P θ a u v)
  · have hx := sub_rect P ((union_subset u.property.2.2 v.property.2.2)
      (test_support P θ a u v h))
    exact (Complex.conjCLE.toContinuousLinearMap.contDiff.contDiffAt.comp x
      (plane_smooth P θ a hx)).mul (combined_smooth P u v).contDiffAt
  apply (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
  filter_upwards [(isClosed_tsupport (test P θ a u v)).isOpen_compl.mem_nhds h] with y hy
  exact image_eq_zero_of_notMem_tsupport hy


theorem test_dy (θ : Torus r) (a : Mode r) (u v : Tests P) (j : Fin r) :
    ∀ᵐ x ∂volume.restrict (rect P),
      action P θ a (raw P (value P u v) (gradient P u v)) j x =
      fderiv ℝ (test P θ a u v) x (unitY n j) := by
  filter_upwards [action_ae P θ a (raw P (value P u v) (gradient P u v)) j,
    gradient_ae P u v (Fin.natAdd n j),value_ae P u v,ae_restrict_mem (rect_meas P)]
    with x ha hg hu hx
  have hc : DifferentiableAt ℝ (conjPlane P θ a) x :=
    Complex.conjCLE.toContinuousLinearMap.differentiableAt.comp x
      ((plane_smooth P θ a hx).differentiableAt (by simp))
  rw [ha,test,fderiv_mul hc ((combined_smooth P u v).differentiable (by simp) x)]
  change conj (plane P θ a x) * (component P (Fin.natAdd n j) (gradient P u v) x -
    rate P θ a j * value P u v x) =
    conj (plane P θ a x) * fderiv ℝ (combined P u v) x (unitY n j) +
    combined P u v x * fderiv ℝ (conjPlane P θ a) x (unitY n j)
  rw [hg,hu,combined_deriv,conjPlane_dy P θ a hx,combined,unitY]
  ring

theorem test_compact (θ : Torus r) (a : Mode r) (u v : Tests P) :
    HasCompactSupport (test P θ a u v) :=
  (u.property.2.1.union v.property.2.1).of_isClosed_subset (isClosed_tsupport _)
    (test_support P θ a u v)

def testPart (θ : Torus r) (a : Mode r) (u v : Tests P) (L : ℂ →L[ℝ] ℝ) : Tests P := by
  refine ⟨L ∘ test P θ a u v,L.contDiff.comp (test_smooth P θ a u v),
    (test_compact P θ a u v).comp_left (map_zero L),?_⟩
  refine subset_trans ?_ ((test_support P θ a u v).trans
    (union_subset u.property.2.2 v.property.2.2))
  exact closure_mono (fun x hx h => hx (by simp [Function.comp,h]))

theorem testPart_deriv (θ : Torus r) (a : Mode r) (u v : Tests P) (L : ℂ →L[ℝ] ℝ)
    (x : X (n+r)) (j : Fin r) :
    fderiv ℝ (testPart P θ a u v L).val x (unitY n j) =
      L (fderiv ℝ (test P θ a u v) x (unitY n j)) := by
  change fderiv ℝ (L ∘ test P θ a u v) x _ = _
  rw [L.fderiv_comp_left ((test_smooth P θ a u v).differentiable (by simp) x)]
  rfl

end Packing.TensorModes
