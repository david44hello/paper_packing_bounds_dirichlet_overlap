-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.20 - Construct bounded phased product modes and identify them on the normalized torus.
module
public import Packing.Core
public import Packing.TensorModes.Base
public import Packing.TensorModes.Parseval

@[expose] public noncomputable section
open MeasureTheory Set Filter
open scoped InnerProductSpace ComplexConjugate Topology ContDiff ENNReal
namespace Packing.TensorModes
open Packing.Product
variable {n r : ℕ}

attribute [local instance] torVol torProb

variable (P : Drum n r)

def modes := (commonModes P.regular P.flow).choose

theorem modes_ae (i : ℕ) : ∀ᵐ x ∂volume.restrict P.base,
    P.phi i x = (((modes P).φ i x : ℝ) : ℂ) := by
  filter_upwards [P.phi_ae i,(commonModes P.regular P.flow).choose_spec i] with x hx hy
  exact hx.trans (congrArg Complex.ofReal hy)

def envelope (i : ℕ) : X n → ℝ := P.base.indicator ((modes P).φ i)

theorem envelope_ae (i : ℕ) : ∀ᵐ x ∂volume.restrict P.base,
    (envelope P i x : ℂ) = P.phi i x := by
  filter_upwards [ae_restrict_mem P.baseOpen.measurableSet,modes_ae P i] with x hx hy
  rw [envelope,indicator_of_mem hx,hy]

theorem smooth_envelope (i : ℕ) : ContDiffOn ℝ ∞ (envelope P i) P.base :=
  (contMDiffOn_iff_contDiffOn.mp ((modes P).smooth i)).congr
    (fun _ h => indicator_of_mem h _)

def angle (θ : Torus r) (l : Lattice r) : X (n+r) →L[ℝ] ℂ :=
  Complex.I • (Complex.ofRealCLM.comp
    ((innerSL ℝ (P.k • P.momentum θ l)).comp vert))

theorem angle_apply (θ : Torus r) (l : Lattice r) (z : X (n+r)) :
    angle P θ l z = Complex.I * (⟪P.k • P.momentum θ l,vert z⟫_ℝ : ℂ) := rfl

def carrier (θ : Torus r) (l : Lattice r) (z : X (n+r)) :=
  Complex.exp (angle P θ l z)

theorem carrier_norm (θ : Torus r) (l : Lattice r) (z : X (n+r)) :
    ‖carrier P θ l z‖ = 1 := by
  simp [carrier,Complex.norm_exp,angle]

theorem carrier_pull (θ : Torus r) (l : Lattice r) (x : X n) (y : Fin r → ℝ) :
    carrier P θ l (P.pull x y) = carrier P θ 0 (P.pull x y) *
      UnitAddTorus.mFourier l (fun i => y i) := by
  have hv : vert (P.pull x y) = WithLp.toLp 2 (P.R • y) := by
    ext i
    change P.pull x y (Fin.natAdd n i) = _
    simp [Drum.pull, Product.join]
  unfold carrier
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, AddCircle.fourier_coe_apply]
  rw [← Complex.exp_sum, ← Complex.exp_add]
  congr 1
  simp only [angle_apply,smul_eq_mul,hv,PiLp.inner_apply, Real.inner_apply,
    PiLp.smul_apply, Pi.smul_apply,Drum.momentum, Pi.zero_apply,
    Int.cast_zero,add_zero]
  simp only [Complex.ofReal_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hk := P.hk
  have hR := P.hR
  push_cast
  field_simp

def twist (θ : Torus r) (t : Torus r) := carrier P θ 0 (P.pull 0 (unitCoord t))

theorem carrier_sample (θ : Torus r) (l : Lattice r) (z : X n × Torus r) :
    carrier P θ l (sample P z) = twist P θ z.2 * UnitAddTorus.mFourier l z.2 := by
  have ht : (fun i => (unitCoord z.2 i : UnitAddCircle)) = z.2 :=
    (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin r => 0)).symm_apply_apply z.2
  have hv : vert (P.pull z.1 (unitCoord z.2)) = vert (P.pull 0 (unitCoord z.2)) := by
    ext i
    change P.pull z.1 _ (Fin.natAdd n i) = P.pull 0 _ (Fin.natAdd n i)
    simp [Drum.pull,Product.join]
  rw [sample,carrier_pull,ht]
  simp only [twist,carrier,angle_apply,hv]

def amp := Real.sqrt P.jac

theorem amp_pos : 0 < amp P := Real.sqrt_pos.mpr (jac_pos P)
theorem amp_sq : (amp P)^2 = P.jac := Real.sq_sqrt (jac_pos P).le

def plane (θ : Torus r) (a : Mode r) (z : X (n+r)) : ℂ :=
  (amp P : ℂ) * envelope P a.1 (headX P z) * carrier P θ a.2 z

theorem plane_bound (θ : Torus r) (a : Mode r) : ∃ B : ℝ, 0 ≤ B ∧
    ∀ z, ‖plane P θ a z‖ ≤ B := by
  obtain ⟨C,hC⟩ := (modes P).bounded a.1
  refine ⟨amp P * |C|,mul_nonneg (amp_pos P).le (abs_nonneg _),fun z => ?_⟩
  rw [plane,norm_mul,carrier_norm,mul_one,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (amp_pos P).le,Complex.norm_real,Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ (amp_pos P).le
  by_cases hx : headX P z ∈ P.base
  · rw [envelope,indicator_of_mem hx]
    exact (hC _ hx).trans (le_abs_self _)
  simp [envelope,hx]

theorem plane_meas (θ : Torus r) (a : Mode r) : Measurable (plane P θ a) := by
  classical
  have hm := ((smooth_envelope P a.1).continuousOn.measurable_piecewise
    (continuousOn_const (c := (0:ℝ))) P.baseOpen.measurableSet)
  have he : Measurable (envelope P a.1) := by
    convert hm using 1
    ext x
    by_cases hx : x ∈ P.base <;> simp [hx,envelope]
  unfold plane carrier headX
  fun_prop

theorem plane_l2 (θ : Torus r) (a : Mode r) :
    MemLp (plane P θ a) 2 (volume.restrict (rect P)) := by
  have := Shell.finite_restrict (rect_bound P)
  obtain ⟨C,_,hC⟩ := plane_bound P θ a
  exact MemLp.of_bound (plane_meas P θ a).aestronglyMeasurable C (ae_of_all _ hC)

def basis (θ : Torus r) (a : Mode r) : H P := (plane_l2 P θ a).toLp _

theorem basis_ae (θ : Torus r) (a : Mode r) :
    (basis P θ a : X (n+r) → ℂ) =ᵐ[volume.restrict (rect P)] plane P θ a :=
  (plane_l2 P θ a).coeFn_toLp

theorem basis_sample (θ : Torus r) (a : Mode r) :
    ∀ᵐ z ∂spaceMeasure P, basis P θ a (sample P z) =
      (amp P : ℂ) * P.phi a.1 z.1 * (twist P θ z.2 * UnitAddTorus.mFourier a.2 z.2) := by
  filter_upwards [sample_ae P (basis_ae P θ a),
    Measure.quasiMeasurePreserving_fst.ae (envelope_ae P a.1)] with z hz hy
  rw [hz,plane,carrier_sample,show headX P (sample P z) = z.1 from head_pull P _ _,hy]

end Packing.TensorModes
