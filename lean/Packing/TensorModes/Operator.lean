-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.20 - Realize the vertical product derivative as a bounded operator on values and vertical derivatives.
module
public import Packing.Core
public import Packing.TensorModes.Pair
public import Packing.TensorModes.Transform

@[expose] public noncomputable section
open MeasureTheory Set Filter
open scoped InnerProductSpace ComplexConjugate Topology ContDiff ENNReal
namespace Packing.TensorModes
open Packing.Product
variable {n r : ℕ}

attribute [local instance] torVol torProb

variable (P : Drum n r)

/-- Multiplication by a fixed conjugate output in the physical box. -/
theorem multiplier_exists (θ : Torus r) (a : Mode r) :
    ∃ T : H P →L[ℂ] H P, ∀ f : H P,
      (T f : X (n+r) → ℂ) =ᵐ[volume.restrict (rect P)]
        fun z => conj (plane P θ a z) * f z := by
  obtain ⟨M,_,hM⟩ := plane_bound P θ a
  let m (z : X (n+r)) := conj (plane P θ a z)
  have hm : Measurable m := Complex.continuous_conj.measurable.comp (plane_meas P θ a)
  have he (f : H P) : MemLp (fun z => m z * f z) 2 (volume.restrict (rect P)) := by
    refine (Lp.memLp f).of_le_mul (hm.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))
      (c := M) ?_
    filter_upwards with z
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (by simpa [m] using hM z) (norm_nonneg _)
  let L : H P →ₗ[ℂ] H P := {
    toFun := fun f => (he f).toLp _
    map_add' := fun f g => by
      apply Lp.ext
      refine ((he (f+g)).coeFn_toLp.trans ?_).trans (Lp.coeFn_add _ _).symm
      filter_upwards [(he f).coeFn_toLp,(he g).coeFn_toLp,Lp.coeFn_add f g] with x hf hg hh
      simp only [hf,hg,hh,Pi.add_apply,mul_add]
    map_smul' := fun c f => by
      apply Lp.ext
      refine ((he (c • f)).coeFn_toLp.trans ?_).trans (Lp.coeFn_smul c _).symm
      filter_upwards [(he f).coeFn_toLp,Lp.coeFn_smul c f] with x hf hh
      simp [hf,hh,mul_left_comm] }
  have hL (f) : ‖L f‖ ≤ M * ‖f‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    have hv : (L f : X (n+r) → ℂ) =ᵐ[volume.restrict (rect P)] fun x => m x * f x :=
      (he f).coeFn_toLp
    filter_upwards [hv] with x hx
    rw [hx,norm_mul]
    exact mul_le_mul_of_nonneg_right (by simpa [m] using hM x) (norm_nonneg _)
  exact ⟨L.mkContinuous _ hL,fun f => (he f).coeFn_toLp⟩

def multiplier (θ : Torus r) (a : Mode r) := (multiplier_exists P θ a).choose

def rate (θ : Torus r) (a : Mode r) (j : Fin r) : ℂ :=
  Complex.I * P.k * (P.momentum θ a.2 j : ℂ)

def raw (f : H P) (g : G P) : Raw P := (f,fun j => component P (Fin.natAdd n j) g)
def jet (θ : Torus r) (a : Mode r) : Raw P :=
  (basis P θ a, fun j => rate P θ a j • basis P θ a)

def action (θ : Torus r) (a : Mode r) : Raw P →L[ℂ] Y P :=
  ContinuousLinearMap.pi fun j =>
    (multiplier P θ a).comp
      (((ContinuousLinearMap.proj j).comp (ContinuousLinearMap.snd ℂ (H P) (Y P))) -
        rate P θ a j • ContinuousLinearMap.fst ℂ (H P) (Y P))

theorem action_apply (θ : Torus r) (a : Mode r) (z : Raw P) (j : Fin r) :
    action P θ a z j = multiplier P θ a (z.2 j - rate P θ a j • z.1) := rfl

theorem action_ae (θ : Torus r) (a : Mode r) (z : Raw P) (j : Fin r) :
    ∀ᵐ x ∂volume.restrict (rect P), action P θ a z j x =
      conj (plane P θ a x) * (z.2 j x - rate P θ a j * z.1 x) := by
  rw [action_apply]
  filter_upwards [(multiplier_exists P θ a).choose_spec (z.2 j - rate P θ a j • z.1),
    Lp.coeFn_sub (z.2 j) (rate P θ a j • z.1),Lp.coeFn_smul (rate P θ a j) z.1]
      with x hx hy hz
  exact hx.trans (by simp only [hy,Pi.sub_apply,hz,Pi.smul_apply,smul_eq_mul])

theorem action_integral (θ : Torus r) (a : Mode r) (z : Raw P) (j : Fin r) :
    (∫ x in rect P, action P θ a z j x) =
      ⟪basis P θ a,z.2 j⟫_ℂ - rate P θ a j * ⟪basis P θ a,z.1⟫_ℂ := by
  rw [← inner_smul_right,← inner_sub_right,L2.inner_def,action_apply]
  apply integral_congr_ae
  filter_upwards [(multiplier_exists P θ a).choose_spec (z.2 j - rate P θ a j • z.1),
    basis_ae P θ a] with x hx hb
  rw [RCLike.inner_apply',hb]
  exact hx

end Packing.TensorModes
