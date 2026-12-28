-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.20 - Compute the phased coefficients, prove product Parseval and reconstruct each physical function.
module
public import Packing.Core
public import Packing.TensorModes.Waves

@[expose] public noncomputable section
open MeasureTheory Set Filter
open scoped InnerProductSpace ComplexConjugate Topology ContDiff ENNReal
namespace Packing.TensorModes
open Packing.Product
variable {n r : ℕ}

attribute [local instance] torVol torProb

variable (P : Drum n r)

theorem twist_norm (θ t : Torus r) : ‖twist P θ t‖ = 1 := carrier_norm _ _ _ _

theorem conj_unit (z : ℂ) (h : ‖z‖ = 1) : conj z * z = 1 := by
  rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,h,one_pow,Complex.ofReal_one]

theorem twist_meas (θ : Torus r) : Measurable (twist P θ) := by
  have hm : Measurable (fun t => P.pull 0 (unitCoord t)) :=
    (pull_meas P).comp (measurable_const.prodMk (cell_preserving r).measurable)
  exact (Complex.continuous_exp.measurable.comp (angle P θ 0).continuous.measurable).comp hm

def profile (θ : Torus r) (f : H P) (i : ℕ) (t : Torus r) :=
  (amp P : ℂ)⁻¹ * conj (twist P θ t) * projection P f i t

theorem profile_norm (θ : Torus r) (f : H P) (i : ℕ) (t : Torus r) :
    ‖profile P θ f i t‖^2 = P.jac⁻¹ * ‖projection P f i t‖^2 := by
  rw [profile,norm_mul,norm_mul,norm_inv,RCLike.norm_conj,twist_norm,mul_one,
    Complex.norm_real,Real.norm_of_nonneg (amp_pos P).le,mul_pow,inv_pow,amp_sq]

theorem profile_mem (θ : Torus r) (f : H P) (i : ℕ) : MemLp (profile P θ f i) 2 volume := by
  have hm : AEStronglyMeasurable (profile P θ f i) volume :=
    (aestronglyMeasurable_const.mul
      (Complex.continuous_conj.measurable.comp (twist_meas P θ)).aestronglyMeasurable).mul
      (projection_l2 P f i).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hm]
  simp_rw [profile_norm]
  exact (projection_l2 P f i).norm.integrable_sq.const_mul _

def wave (θ : Torus r) (f : H P) (i : ℕ) : Wave r :=
  (profile_mem P θ f i).toLp _

theorem wave_ae (θ : Torus r) (f : H P) (i : ℕ) :
    (wave P θ f i : Torus r → ℂ) =ᵐ[volume] profile P θ f i :=
  (profile_mem P θ f i).coeFn_toLp

theorem wave_mass (θ : Torus r) (f : H P) :
    HasSum (fun i => ∫ t, ‖wave P θ f i t‖^2) (‖f‖^2) := by
  have h := (projection_mass P f).mul_left P.jac⁻¹
  rw [inv_mul_cancel_left₀ (jac_pos P).ne'] at h
  refine h.congr_fun fun i => ?_
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [wave_ae P θ f i] with t ht
  rw [ht,profile_norm]

theorem coeff_eq (θ : Torus r) (f : H P) (a : Mode r) :
    ⟪basis P θ a, f⟫_ℂ = fourier (wave P θ f) a := by
  have h := L2.integrable_inner (𝕜 := ℂ) (basis P θ a) f
  have hi := sample_integrable P h
  have he := sample_integral P h
  rw [integral_prod_symm _ hi,Complex.real_smul,← L2.inner_def] at he
  apply mul_left_cancel₀ (show (P.jac : ℂ) ≠ 0 by exact_mod_cast (jac_pos P).ne')
  rw [← he,Product.fourier,UnitAddTorus.mFourierCoeff, ← integral_const_mul]
  have hae := Measure.ae_ae_of_ae_prod
    (Measure.measurePreserving_swap.quasiMeasurePreserving.ae (basis_sample P θ a))
  apply integral_congr_ae
  filter_upwards [hae, wave_ae P θ f a.1] with t ht hw
  rw [hw,profile,projection,smul_eq_mul,UnitAddTorus.mFourier_neg]
  simp only [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ht] with x hx
  dsimp only [Prod.swap] at hx
  rw [hx,RCLike.inner_apply',← amp_sq]
  have ha : (amp P : ℂ) ≠ 0 := by exact_mod_cast (amp_pos P).ne'
  simp only [map_mul,Complex.conj_ofReal,Complex.ofReal_pow]
  field_simp


theorem wave_basis (θ : Torus r) (b : Mode r) (i : ℕ) :
    wave P θ (basis P θ b) i =
      (if i = b.1 then (1:ℂ) else 0) • UnitAddTorus.mFourierLp 2 b.2 := by
  apply Lp.ext
  have hae := Measure.ae_ae_of_ae_prod
    (Measure.measurePreserving_swap.quasiMeasurePreserving.ae (basis_sample P θ b))
  refine ((wave_ae P θ _ _).trans ?_).trans (Lp.coeFn_smul _ _).symm
  filter_upwards [hae,UnitAddTorus.coeFn_mFourierLp 2 b.2] with t ht he
  have hp : projection P (basis P θ b) i t = (amp P : ℂ) *
      (twist P θ t * UnitAddTorus.mFourier b.2 t) * ⟪P.phi i,P.phi b.1⟫_ℂ := by
    rw [projection,L2.inner_def,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [ht] with x hx
    dsimp only [Prod.swap] at hx
    rw [hx,RCLike.inner_apply']
    ring
  rw [profile,hp,orthonormal_iff_ite.mp P.phi_orth,Pi.smul_apply,smul_eq_mul,he]
  have ha : (amp P : ℂ) ≠ 0 := by exact_mod_cast (amp_pos P).ne'
  have h1 := conj_unit _ (twist_norm P θ t)
  calc
    _ = (conj (twist P θ t) * twist P θ t) *
        ((if i = b.1 then (1:ℂ) else 0) * UnitAddTorus.mFourier b.2 t) := by
      field_simp
    _ = _ := by rw [h1,one_mul]

theorem basis_orth (θ : Torus r) : Orthonormal ℂ (basis P θ) := by
  classical
  apply orthonormal_iff_ite.mpr
  intro a b
  rw [coeff_eq,Product.fourier,← UnitAddTorus.mFourierBasis_repr,
    HilbertBasis.repr_apply_apply, UnitAddTorus.coe_mFourierBasis,wave_basis,inner_smul_right,
    orthonormal_iff_ite.mp UnitAddTorus.orthonormal_mFourier]
  by_cases h : a.1 = b.1 <;> simp [Prod.ext_iff,h]

theorem parseval (θ : Torus r) (f : H P) :
    HasSum (fun a => ‖⟪basis P θ a,f⟫_ℂ‖^2) (‖f‖^2) := by
  simp_rw [coeff_eq]
  exact product_parseval _ (wave_mass P θ f)

theorem reconstruct (θ : Torus r) (f : H P) :
    HasSum (fun a => ⟪basis P θ a,f⟫_ℂ • basis P θ a) f := by
  have ht : (Submodule.span ℂ (Set.range (basis P θ)))ᗮ = ⊥ := by
    apply eq_bot_iff.mpr
    intro g hg
    have he (a) : ⟪basis P θ a,g⟫_ℂ = 0 :=
      hg _ (Submodule.subset_span (mem_range_self a))
    have h := parseval P θ g
    simp only [he,norm_zero,zero_pow (by decide : 2 ≠ 0)] at h
    have hh := h.unique hasSum_zero
    simpa using hh
  let B := HilbertBasis.mkOfOrthogonalEqBot (basis_orth P θ) ht
  simpa only [HilbertBasis.repr_apply_apply,B,HilbertBasis.coe_mkOfOrthogonalEqBot] using
    B.hasSum_repr f

end Packing.TensorModes
