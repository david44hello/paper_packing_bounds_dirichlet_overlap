-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Spectral projections and disjoint extraction in Section 7.
module
public import Packing.Core
public import Packing.Extraction.Dirichlet

@[expose] public noncomputable section
open Bornology Filter MeasureTheory Set HeatDomain TauCeti TauCeti.Manifold
open PaperLib.RiemannianGeometry
open scoped InnerProductSpace RealInnerProductSpace Topology ENNReal Function
namespace Packing.Extraction
variable {d m : ℕ} {U V : Set (X d)} {s t k : ℝ}

open TopologicalSpace
attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace
variable {Ω F : Opens (X d)}
set_option maxHeartbeats 600000

open scoped Gradient ContDiff

/-- Gaussian Faber–Krahn in its standard normalization, CCLP (2.6).
Only compact smooth tests are requested, with density (2π)^(-d/2) exp(-|x|²/2). -/
def StandardFK (d : ℕ) (g : ℝ → ℝ) : Prop :=
  ∀ A : Set (X d), IsOpen A →
    (∫ x in A, heatKernel (1/2) x) ∈ Ioo (0 : ℝ) 1 →
    ∀ f : testFunctions A,
      g (∫ x in A, heatKernel (1/2) x) * (∫ x in A, heatKernel (1/2) x * (f.val x)^2) ≤
      ∫ x in A, heatKernel (1/2) x * ‖∇ f.val x‖^2

/-- Multiplication by a bounded continuous scalar is continuous on L².
Thus the weighted quadratic forms pass through Dirichlet approximation. -/
theorem weight_cont {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {μ : Measure (X d)} {b : X d → ℝ} {A : ℝ} (ha : 0 ≤ A)
    (hb : Continuous b) (h : ∀ x, |b x| ≤ A) :
    Continuous (fun u : Lp H 2 μ => ∫ x, b x * ‖u x‖^2 ∂μ) := by
  have hm (u : Lp H 2 μ) : MemLp (fun x => b x • u x) 2 μ := by
    refine ((Lp.memLp u).norm.const_mul A).mono'
      (hb.aestronglyMeasurable.smul (Lp.aestronglyMeasurable u)) (Eventually.of_forall fun x => ?_)
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (h x) (norm_nonneg _)
  let L := fun u : Lp H 2 μ => (hm u).toLp _
  have hL : Continuous L := by
    apply (show LipschitzWith ⟨A,ha⟩ L from ?_).continuous
    refine LipschitzWith.of_dist_le_mul fun u v => ?_
    rw [dist_eq_norm,dist_eq_norm]
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [Lp.coeFn_sub (L u) (L v), (hm u).coeFn_toLp,(hm v).coeFn_toLp,
      Lp.coeFn_sub u v] with x hx hu hv he
    simp only [L,Pi.sub_apply] at *
    rw [hx,hu,hv,he,← smul_sub,norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (h x) (norm_nonneg _)
  refine (hL.inner (𝕜 := ℝ) continuous_id).congr fun u => ?_
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(hm u).coeFn_toLp] with x hx
  simp only [L,hx,real_inner_smul_left,id_eq,real_inner_self_eq_norm_sq]

/-- Pull back a Gaussian integral under the affine change of variables. -/
theorem gauss_transform (ho : IsOpen U) (p : X d) (hs : 0 < s) (f : X d → ℝ) :
    let r := Real.sqrt (2*s)
    let A := fun x => r • x + p
    (∫ x in A ⁻¹' U, heatKernel (1/2) x * f (A x)) =
      ∫ y in U, heatKernel s (y-p) * f y := by
  intro r A
  have hr : 0 < r := Real.sqrt_pos.mpr (by positivity)
  let w := U.indicator (fun y => heatKernel s (y-p) * f y)
  have ht : (∫ x, w (A x)) = (r ^ d)⁻¹ * ∫ y, w y := by
    have he := Measure.integral_comp_smul_of_nonneg volume
      (fun y : X d => w (y+p)) r (hR := hr.le)
    rw [integral_add_right_eq_self w p] at he
    simpa only [A,X,Space,finrank_euclideanSpace_fin,smul_eq_mul] using he
  have hg (x : X d) : heatKernel s (A x - p) = (r^d)⁻¹ * heatKernel (1/2) x := by
    have h1 := heatKernel_mul_eq_mul_heatKernel_smul
      (s := (1:ℝ)/2) (show 0 ≤ 2*s by positivity) (A x-p)
    rw [show 2*s*(1/2) = s by ring] at h1
    change _ = r⁻¹ ^ Module.finrank ℝ (X d) * heatKernel (1/2) (r⁻¹ • (A x-p)) at h1
    simp only [X,Space,finrank_euclideanSpace_fin,A,add_sub_cancel_right,
      inv_smul_smul₀ hr.ne',inv_pow] at h1
    simpa only [A,add_sub_cancel_right] using h1
  have hA : Continuous A := by unfold A; fun_prop
  rw [← integral_indicator (ho.preimage hA).measurableSet,← integral_indicator ho.measurableSet]
  apply mul_left_cancel₀ (by positivity : (r^d)⁻¹ ≠ 0)
  refine Eq.trans ?_ ht
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : A x ∈ U
  · rw [indicator_of_mem (show x ∈ A ⁻¹' U from hx)]
    unfold w
    rw [indicator_of_mem hx,hg,mul_assoc]
  · rw [indicator_of_notMem (show x ∉ A ⁻¹' U from hx),mul_zero]
    exact (indicator_of_notMem hx _).symm

theorem gauss_gradient (p : X d) (r : ℝ) {f : X d → ℝ} (hf : ContDiff ℝ ∞ f) (x : X d) :
    ∇ (fun z => f (r • z + p)) x = r • ∇ f (r • x + p) := by
  have hd := (hf.differentiable (by simp) (r • x + p)).hasFDerivAt
  have hx := ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul r).add_const p
  apply HasGradientAt.gradient
  rw [hasGradientAt_iff_hasFDerivAt,gradient,map_smul,LinearIsometryEquiv.apply_symm_apply]
  refine (hd.comp x hx).congr_fderiv ?_
  ext y
  simp

theorem fk_test {g : ℝ → ℝ} (hf : StandardFK d g) (h : RegularData U) (p : X d)
    (hs : 0 < s) (u : testFunctions U) :
    g (gauss U p s) * (∫ x in U, heatKernel s (x-p) * (u.val x)^2) ≤
      s * (2 * ∫ x in U, heatKernel s (x-p) * ‖∇ u.val x‖^2) := by
  let r := Real.sqrt (2*s)
  have hr : 0 < r := Real.sqrt_pos.mpr (by positivity)
  let A : X d ≃ₜ X d := (Homeomorph.smul (isUnit_iff_ne_zero.mpr hr.ne').unit).trans
    (Homeomorph.addRight p)
  have hA : ContDiff ℝ ∞ A := (contDiff_const.smul contDiff_id).add contDiff_const
  let V := A ⁻¹' U
  have he (f : X d → ℝ) : (∫ x in V, heatKernel (1/2) x * f (A x)) =
      ∫ y in U, heatKernel s (y-p) * f y := gauss_transform h.isOpen p hs f
  have hm : (∫ x in V, heatKernel (1/2) x) = gauss U p s := by
    simpa only [gauss,mul_one] using he (fun _ => 1)
  let v : testFunctions V := ⟨u.val ∘ A, u.property.1.comp hA, u.property.2.1.comp_homeomorph A,
    (tsupport_comp_subset_preimage _ A.continuous).trans (preimage_mono u.property.2.2)⟩
  have hv := hf V (h.isOpen.preimage A.continuous)
    (hm.symm ▸ gauss_bounds h p hs) v
  have hgrad (x : X d) : ‖∇ v.val x‖^2 = 2*s * ‖∇ u.val (A x)‖^2 := by
    have hd : ∇ v.val x = r • ∇ u.val (A x) := gauss_gradient p r u.property.1 x
    rw [hd,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
    rw [show r^2 = 2*s from Real.sq_sqrt (by positivity)]
  rw [hm] at hv
  refine le_trans (le_of_eq ?_) (hv.trans (le_of_eq ?_))
  · rw [← he (fun y => (u.val y)^2)]
    rfl
  · rw [← he (fun y => ‖∇ u.val y‖^2),← integral_const_mul,← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun x => by dsimp only; rw [hgrad]; ring)

/-- Density of the actual HeatDomain tests supplies the Sobolev form of CCLP. -/
theorem StandardFK.scaled {g : ℝ → ℝ} (hf : StandardFK d g) : FaberKrahn d g := by
  intro U h p s hs v
  let b := fun x : X d => heatKernel s (x-p)
  have hb : Continuous b := ((contDiff_heatKernel s (k := 1)).continuous.comp
    (continuous_id.sub continuous_const))
  have hbound (x : X d) : |b x| ≤ peak d s := by
    rw [abs_of_pos (show 0 < b x from heatKernel_pos hs _)]
    simpa only [peak,X,Space,finrank_euclideanSpace_fin,b] using heatKernel_le hs (x-p)
  let Ω : Opens (X d) := ⟨U,h.isOpen⟩
  let A := fun u : Dom Ω => ∫ x in U, b x * ‖valL Ω u x‖^2
  let B := fun u : Dom Ω => ∫ x in U, b x * ‖gradL Ω u x‖^2
  have hA : Continuous A :=
    (weight_cont (peak_pos _ hs).le hb hbound).comp (valL Ω).continuous
  have hB : Continuous B :=
    (weight_cont (peak_pos _ hs).le hb hbound).comp (gradL Ω).continuous
  suffices g (gauss U p s) * A v ≤ s * (2 * B v) by
    simp only [A,Real.norm_eq_abs,sq_abs] at this
    exact this
  refine (embedTestsW_dense h.isOpen 2).induction_on v
    (isClosed_le (continuous_const.mul hA) (continuous_const.mul (continuous_const.mul hB))) ?_
  intro u
  refine le_trans (le_of_eq ?_) ((fk_test hf h p hs u).trans (le_of_eq ?_))
  · apply congrArg (g (gauss U p s) * ·)
    apply integral_congr_ae
    have he : (valL Ω (embedTestsW h.isOpen 2 u) : X d → ℝ) =ᵐ[volume.restrict U] u.val :=
      value_embedTestsW_ae h.isOpen 2 u
    filter_upwards [he] with x hx
    simp only [hx,Real.norm_eq_abs,sq_abs,b]
  · apply congrArg (s * ·)
    apply congrArg (2 * ·)
    apply integral_congr_ae
    have he : (gradL Ω (embedTestsW h.isOpen 2 u) : X d → X d) =ᵐ[volume.restrict U] ∇ u.val :=
      gradient_embedTestsW_ae h.isOpen 2 u
    filter_upwards [he] with x hx
    simp only [hx,b]

end Packing.Extraction
