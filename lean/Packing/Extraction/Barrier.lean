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

open Metric

open TopologicalSpace
attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace
variable {Ω F : Opens (X d)}
set_option maxHeartbeats 600000

open scoped ContDiff Gradient

theorem Harmonic.add {f g : X d → ℝ} (hf : Harmonic Ω t f) (hg : Harmonic Ω t g) :
    Harmonic Ω t (fun x => f x + g x) := by
  obtain ⟨u,hu,h1⟩ := hf
  obtain ⟨v,hv,h2⟩ := hg
  refine ⟨u+v,?_,fun w => ?_⟩
  · filter_upwards [W1p.value_add_ae u v, hu,hv] with x hx hfx hgx
    rw [hx,Pi.add_apply,hfx,hgx]
  · rw [map_add]
    change pairForm Ω t u (w : Sob Ω) + pairForm Ω t v (w : Sob Ω) = 0
    rw [h1,h2,add_zero]

theorem Harmonic.mul {f : X d → ℝ} (hf : Harmonic Ω t f) (c : ℝ) :
    Harmonic Ω t (fun x => c * f x) := by
  obtain ⟨u,hu,h1⟩ := hf
  refine ⟨c • u,?_,fun w => ?_⟩
  · rw [map_smul]
    filter_upwards [Lp.coeFn_smul c (W1p.value u),hu] with x hx hfx
    rw [hx,Pi.smul_apply,smul_eq_mul,hfx]
  · rw [map_smul]
    change c * pairForm Ω t u (w : Sob Ω) = 0
    rw [h1,mul_zero]

theorem Harmonic.sum {ι : Type} (f : ι → X d → ℝ) (s : Finset ι)
    (hf : ∀ i, Harmonic Ω t (f i)) : Harmonic Ω t (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    refine ⟨0,?_,fun w => ?_⟩
    · rw [map_zero]; exact Lp.coeFn_zero _ _ _
    · simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i).add ih

def plane (q a y : X d) := Real.exp (⟪q,y⟫_ℝ - ⟪q,a⟫_ℝ)

theorem plane_grad (q a x : X d) : ∇ (plane q a) x = plane q a x • q := by
  apply HasGradientAt.gradient
  rw [hasGradientAt_iff_hasFDerivAt]
  have hg := ((hasGradientAt_inner_const_left (𝕜 := ℝ) q x).hasFDerivAt.sub_const ⟪q,a⟫_ℝ).exp
  rw [map_smul]
  exact hg

theorem plane_harmonic (hb : IsBounded (Ω : Set (X d))) (q a : X d) (ht : t * ‖q‖^2 = 1) :
    Harmonic Ω t (plane q a) := by
  let f := plane q a
  have hf : ContDiff ℝ ∞ f := by
    exact (((innerSL ℝ q).contDiff).sub contDiff_const).exp
  obtain ⟨B,hB,hg⟩ := W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
    (mu := volume) (Omega := Ω) (p := 2) isOpen_univ
    (hf.of_le (by simp : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).contDiffOn hb.isCompact_closure
    subset_closure (subset_univ _)
  refine ⟨B,hB,fun w => ?_⟩
  obtain ⟨M,hM⟩ := hb.isCompact_closure.exists_bound_of_continuousOn hf.continuous.continuousOn
  let C := |M| * (1 + ‖q‖)
  have hC : 0 ≤ C := by unfold C; positivity
  have h1 (x) (hx : x ∈ Ω) : |f x| ≤ C := by
    unfold C
    have hmx : |f x| ≤ M := hM x (subset_closure hx)
    nlinarith [le_abs_self M,mul_nonneg (abs_nonneg M) (norm_nonneg q)]
  have h2 (x) (hx : x ∈ Ω) : ‖∇ f x‖ ≤ C := by
    unfold f
    rw [plane_grad,norm_smul,Real.norm_eq_abs]
    unfold C
    have hmx : |plane q a x| ≤ |M| := (hM x (subset_closure hx)).trans (le_abs_self M)
    nlinarith [mul_le_mul_of_nonneg_right hmx (norm_nonneg q),abs_nonneg M]
  let v : Dom Ω := ⟨W1p.contDiffSMul f hf hC h1 h2 (w : Sob Ω),
    W1p.contDiffSMul_mem_w1p0Submodule hf hC h1 h2 w.property⟩
  rw [pair_apply,L2.inner_def,L2.inner_def, ← integral_const_mul,
    ← integral_add (L2.integrable_inner _ _) ((L2.integrable_inner _ _).const_mul t)]
  refine Eq.trans ?_ ((congrArg (t * ·) (W1p0.setIntegral_inner_gradient_eq_zero hb v q)).trans
    (mul_zero t))
  rw [← integral_const_mul]
  apply integral_congr_ae
  have hv := W1p.gradient_contDiffSMul_ae hf hC h1 h2 (w : Sob Ω)
  filter_upwards [hB,hg,hv] with x hx hy hz
  change _ = t * ⟪W1p.gradient (W1p.contDiffSMul f hf hC h1 h2 (w : Sob Ω)) x,q⟫_ℝ
  rw [hx,hy,hz]
  unfold f
  rw [plane_grad,inner_add_left,real_inner_smul_left,real_inner_smul_left,real_inner_smul_left,
    real_inner_smul_left,real_inner_self_eq_norm_sq,Real.inner_apply,real_inner_comm q]
  linear_combination - (W1p.value (w : Sob Ω) x * plane q a x) * ht


def direction (d : ℕ) (k : ℝ) (i : Fin d) : X d := k • EuclideanSpace.basisFun (Fin d) ℝ i
def shelter (k : ℝ) (a y : X d) : ℝ :=
  ∑ i : Fin d, (plane (direction d k i) a y + plane (-(direction d k i)) a y)

theorem shelter_harmonic (hb : IsBounded (Ω : Set (X d))) (ht : t*k^2 = 1) (a : X d) :
    Harmonic Ω t (shelter k a) := by
  refine Harmonic.sum (fun i x => plane (direction d k i) a x + plane (-(direction d k i)) a x)
    Finset.univ (fun i => ?_)
  have hi : t * ‖direction d k i‖ ^ 2 = 1 := by
    simpa [direction,norm_smul,Real.norm_eq_abs] using ht
  exact (plane_harmonic hb _ _ hi).add (plane_harmonic hb _ _ (by rw [norm_neg,hi]))

theorem shelter_self (k : ℝ) (a : X d) : shelter k a a = 2*d := by
  simp [shelter,plane,mul_comm]; ring

theorem shelter_cont (k : ℝ) (a : X d) : Continuous (shelter k a) := by
  unfold shelter plane
  fun_prop

theorem shelter_center (k : ℝ) (x : X d) : Continuous fun a => shelter k a x := by
  unfold shelter plane
  fun_prop

theorem shelter_le_exp_aux (hd : 1 ≤ d) (z : X d) :
    ∃ i, ‖z‖ ≤ (d:ℝ) * |⟪EuclideanSpace.basisFun (Fin d) ℝ i,z⟫_ℝ| := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  have : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ
    (fun j => ‖⟪b j,z⟫_ℝ‖) Finset.univ_nonempty
  refine ⟨i,(b.norm_le_card_mul_iSup_norm_inner z).trans ?_⟩
  rw [Fintype.card_fin]
  have h1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  refine mul_le_mul (Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩) ?_
    (le_ciSup_of_le (by simp) i (norm_nonneg _)) (by positivity)
  exact ciSup_le fun j => hi j (Finset.mem_univ j)

theorem exp_le_shelter (hd : 1 ≤ d) (hk : 0 < k) (a y : X d) :
    Real.exp (k * ‖y-a‖ / d) ≤ shelter k a y := by
  obtain ⟨i,hi⟩ := shelter_le_exp_aux hd (y-a)
  let q := direction d k i
  have hd0 : (0:ℝ) < d := by exact_mod_cast hd
  have hq : k * ‖y-a‖ / d ≤ |⟪q,y⟫_ℝ - ⟪q,a⟫_ℝ| := by
    rw [← inner_sub_right]
    dsimp only [q,direction]
    rw [real_inner_smul_left, abs_mul,abs_of_pos hk,div_le_iff₀ hd0]
    linarith [mul_le_mul_of_nonneg_left hi hk.le]
  unfold shelter
  refine (Real.exp_le_exp.mpr hq).trans (le_trans ?_
    (Finset.single_le_sum (f := fun j => plane (direction d k j) a y +
      plane (-(direction d k j)) a y) (fun _ _ => by unfold plane; positivity) (Finset.mem_univ i)))
  change _ ≤ plane q a y + plane (-q) a y
  unfold plane
  rw [inner_neg_left,inner_neg_left,show -⟪q,y⟫_ℝ - -⟪q,a⟫_ℝ = -(⟪q,y⟫_ℝ - ⟪q,a⟫_ℝ) by ring]
  rcases le_total 0 (⟪q,y⟫_ℝ - ⟪q,a⟫_ℝ) with h | h
  · rw [abs_of_nonneg h]; exact le_add_of_nonneg_right (Real.exp_pos _).le
  · rw [abs_of_nonpos h]; exact le_add_of_nonneg_left (Real.exp_pos _).le


/-- Exponential averaging replaces the smooth grid. Its d-th root is dominated
from any fixed center by a sum of elementary positive solutions. -/
def envelope (k : ℝ) (D : Set (X d)) (x : X d) : ℝ :=
  k ^ d * Real.exp 1 * ∫ y in D, Real.exp (-(k * ‖x-y‖))

def factor (k : ℝ) (D : Set (X d)) (x : X d) : ℝ := envelope k D x ^ (1/(d:ℝ))

def kernelCost (d : ℕ) : ℝ := Real.exp 1 * ∫ x : X d, Real.exp (-‖x‖)

theorem kernelCost_nonneg (d : ℕ) : 0 ≤ kernelCost d :=
  mul_nonneg (Real.exp_pos _).le (integral_nonneg fun _ => (Real.exp_pos _).le)

theorem envelope_nn (hk : 0 < k) (D : Set (X d)) (x : X d) : 0 ≤ envelope k D x :=
  mul_nonneg (by positivity) (integral_nonneg fun _ => (Real.exp_pos _).le)

theorem factor_nn (hk : 0 < k) (D : Set (X d)) (x : X d) : 0 ≤ factor k D x :=
  Real.rpow_nonneg (envelope_nn hk D x) _

theorem env_cont {D : Set (X d)} (hk : 0 < k) (hb : IsBounded D) :
    Continuous (envelope k D) := by
  have : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  apply continuous_const.mul
  refine continuous_of_dominated (bound := fun _ => 1)
    (fun x => Continuous.aestronglyMeasurable (by fun_prop)) (fun x => ?_)
    (integrable_const _) (Eventually.of_forall fun y => by fun_prop)
  filter_upwards with y
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))

theorem factor_cont {D : Set (X d)} (hk : 0 < k) (hb : IsBounded D) :
    Continuous (factor k D) :=
  (env_cont hk hb).rpow_const (fun _ => Or.inr (by positivity))

theorem env_int (hk : 0 < k) (x : X d) :
    Integrable (fun y => Real.exp (-(k * ‖x-y‖))) :=
  (volume.measurePreserving_sub_left x).integrable_comp_of_integrable
    (integrable_exp_neg_mul_norm volume hk)

theorem factor_center (_hd : 1 ≤ d) (hk : 0 < k) (D : Set (X d)) (a x : X d) :
    factor k D x ≤ factor k D a * Real.exp (k * ‖x-a‖ / d) := by
  have hi : envelope k D x ≤ envelope k D a * Real.exp (k * ‖x-a‖) := by
    unfold envelope
    rw [mul_assoc _ (∫ _ in D, _),← integral_mul_const]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine integral_mono (env_int hk x).integrableOn ((env_int hk a).integrableOn.mul_const _)
      (fun y => ?_)
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have ht := norm_sub_le_norm_sub_add_norm_sub a x y
    rw [norm_sub_rev a x] at ht
    linarith [mul_le_mul_of_nonneg_left ht hk.le]
  refine (Real.rpow_le_rpow (envelope_nn hk _ _) hi
    (show 0 ≤ 1/(d:ℝ) by positivity)).trans ?_
  rw [Real.mul_rpow (envelope_nn hk _ _) (Real.exp_pos _).le,
    ← Real.exp_mul, mul_one_div]
  exact le_rfl

theorem factor_lower (hk : 0 < k) {D T : Set (X d)} (hb : IsBounded D)
    (x : X d) (hT : MeasurableSet T) (hsub : T ⊆ D)
    (hx : T ⊆ ball x k⁻¹) :
    k^d * Packing.vol T ≤ envelope k D x := by
  have : IsFiniteMeasure (volume.restrict T) :=
    isFiniteMeasure_restrict.mpr (hb.subset hsub).measure_lt_top.ne
  have hi := env_int hk x
  unfold envelope
  rw [mul_assoc, ← integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hfi := hi.const_mul (Real.exp 1)
  refine le_trans ?_ (setIntegral_mono_set hfi.integrableOn
    (Eventually.of_forall fun y => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
    (Eventually.of_forall hsub))
  have he : Packing.vol T = ∫ _ in T, (1 : ℝ) := by
    rw [setIntegral_const,smul_eq_mul,mul_one]; rfl
  rw [he]
  apply setIntegral_mono_on (integrable_const _) hfi.integrableOn hT
  intro y hy
  rw [← Real.exp_add,Real.one_le_exp_iff]
  have hlt := mem_ball.mp (hx hy)
  rw [dist_eq_norm, norm_sub_rev] at hlt
  linarith [mul_lt_mul_of_pos_left hlt hk, mul_inv_cancel₀ hk.ne']

theorem env_total (hk : 0 < k) (hU : IsBounded U) {D : Set (X d)} (hb : IsBounded D) :
    (∫ x in U, envelope k D x) ≤ kernelCost d * Packing.vol D := by
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hU.measure_lt_top.ne
  have : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have hi (y : X d) : (∫ x in U, Real.exp (-(k * ‖x-y‖))) ≤
      (k^d)⁻¹ * ∫ x : X d, Real.exp (-‖x‖) := by
    refine (setIntegral_le_integral ((integrable_exp_neg_mul_norm volume hk).comp_sub_right y)
      (Eventually.of_forall fun _ => (Real.exp_pos _).le)).trans ?_
    rw [integral_sub_right_eq_self (fun z => Real.exp (-(k * ‖z‖))) y]
    have he := Measure.integral_comp_smul_of_nonneg volume
      (fun x : X d => Real.exp (-‖x‖)) k (hR := hk.le)
    simpa only [X,Space,finrank_euclideanSpace_fin,norm_smul,Real.norm_eq_abs,
      abs_of_pos hk,smul_eq_mul] using he.le
  have hp : Integrable (Function.uncurry (fun x y : X d => Real.exp (-(k * ‖x-y‖))))
      ((volume.restrict U).prod (volume.restrict D)) := by
    refine (integrable_const (1:ℝ)).mono' (Continuous.aestronglyMeasurable
      (by unfold Function.uncurry; fun_prop)) ?_
    filter_upwards with z
    simp only [Function.uncurry,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  unfold envelope kernelCost
  rw [integral_const_mul, integral_integral_swap hp]
  refine (mul_le_mul_of_nonneg_left (integral_mono hp.integral_prod_right
    (integrable_const _) hi) (by positivity : 0 ≤ k^d * Real.exp 1)).trans (le_of_eq ?_)
  rw [setIntegral_const,smul_eq_mul]
  unfold Packing.vol
  simp only [MeasureTheory.measureReal_def]
  field_simp

end Packing.Extraction
