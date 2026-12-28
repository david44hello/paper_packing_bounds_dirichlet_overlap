-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Spectral projections and disjoint extraction in Section 7.
module
public import Packing.Core
public import Packing.Extraction.Barrier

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

theorem value_sum {S : Finset ℕ} (c : ℕ → ℝ) (v : ℕ → Dom Ω) :
    (valL Ω (∑ i ∈ S, c i • v i) : X d → ℝ) =ᵐ[volume.restrict (Ω : Set (X d))]
      fun x => ∑ i ∈ S, c i * valL Ω (v i) x := by
  simp only [map_sum,map_smul]
  refine (Lp.coeFn_finsetSum S (fun i => c i • valL Ω (v i))).trans ?_
  filter_upwards [ae_all_iff.mpr (fun i => Lp.coeFn_smul (c i) (valL Ω (v i)))] with x hx
  simp only [Finset.sum_apply,hx,Pi.smul_apply,smul_eq_mul]

/-- A local radius with controlled growth. -/
structure Weight (k : ℝ) (W : X d → ℝ) : Prop where
  cont : Continuous W
  nn : ∀ x, 0 ≤ W x
  move : ∀ a x, W x ≤ W a * Real.exp (k * ‖x-a‖ / d)

theorem factor_weight {D : Set (X d)} (hd : 1 ≤ d) (hk : 0 < k) (hb : IsBounded D)
    {C : ℝ} (hC : 0 ≤ C) : Weight k (fun x => C * factor k D x) := by
  refine ⟨continuous_const.mul (factor_cont hk hb), fun x => mul_nonneg hC (factor_nn hk D x),
    fun a x => ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (factor_center hd hk D a x) hC

section
variable {h : RegularData U} {M : Modes h} {v : ℕ → Dom h.opens} {S : Finset ℕ} {W : X d → ℝ}

def cut (M : Modes h) (S : Finset ℕ) (W : X d → ℝ) : Set (X d) :=
  {x | x ∈ U ∧ W x < radius M S x}

theorem cut_open (M : Modes h) (S : Finset ℕ) (hW : Continuous W) : IsOpen (cut M S W) := by
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨hx,hx'⟩
  exact inter_mem (h.isOpen.mem_nhds hx)
    (ContinuousAt.eventually_lt (hW.continuousAt)
      ((radius_continuous M S).continuousAt (h.isOpen.mem_nhds hx)) hx')

/-- Test the vector error in an arbitrary direction. The barrier is centered
at a and dominates the radius on the whole discarded region. -/
theorem directional (hw : WeakBasis M v) (hF : F ≤ h.opens)
    (hk : 0 < k) (ht : t*k^2 = 1) (ht0 : 0 < t) (hW : Weight k W)
    (hcut : cut M S W ⊆ (F : Set (X d))) (z : ℕ → Dom F)
    (he : ∀ i (w : Dom F), shifted h.opens t (v i - W1p0.extendByZeroL hF (z i))
      (W1p0.extendByZeroL hF w) = 0)
    (c : ℕ → ℝ) (a : X d) {R : ℝ} (hR : Real.sqrt (∑ i ∈ S, c i ^ 2) ≤ R) :
    ∀ᵐ x ∂volume.restrict U,
      (∑ i ∈ S, c i * valL h.opens (v i - W1p0.extendByZeroL hF (z i)) x) ≤
        (R * W a) * shelter k a x := by
  let u := ∑ i ∈ S, c i • v i
  let y := ∑ i ∈ S, c i • z i
  let f := fun x => ∑ i ∈ S, c i * M.φ i x
  let b := fun x => (R * W a) * shelter k a x
  let e := fun i => v i - W1p0.extendByZeroL hF (z i)
  have hR0 := (Real.sqrt_nonneg _).trans hR
  have hb (x) : W x ≤ W a * shelter k a x :=
    (hW.move a x).trans (mul_le_mul_of_nonneg_left (exp_le_shelter h.dim hk a x) (hW.nn a))
  have hsmall (x) (hx : x ∈ U) (hn : x ∉ F) : f x ≤ b x := by
    have hr : radius M S x ≤ W x := le_of_not_gt fun hl => hn (hcut ⟨hx,hl⟩)
    unfold b
    rw [mul_assoc]
    exact (Real.sum_mul_le_sqrt_mul_sqrt S c (fun i => M.φ i x)).trans
      (mul_le_mul hR (hr.trans (hb x)) (Real.sqrt_nonneg _) hR0)
  have hu : W1p.value (u : Sob h.opens) =ᵐ[volume.restrict U] f := by
    refine (value_sum (S := S) c v).trans ?_
    filter_upwards [ae_all_iff.mpr hw.smoothRep] with x hx
    simp only [hx,f]
  have hc : ContinuousOn f U :=
    continuousOn_finsetSum _ fun i _ => continuousOn_const.mul (M.smooth i).continuousOn
  have hn (x) : 0 ≤ b x := by
    unfold b
    rw [mul_assoc]
    exact mul_nonneg hR0 ((hW.nn x).trans (hb x))
  have hy : u - W1p0.extendByZeroL hF y = ∑ i ∈ S, c i • e i := by
    simp only [u,y,e,map_sum,map_smul,smul_sub,Finset.sum_sub_distrib]
  have hweak (w : Dom F) : shifted h.opens t (u - W1p0.extendByZeroL hF y)
      (W1p0.extendByZeroL hF w) = 0 := by
    have hsym (x y : Dom h.opens) : shifted h.opens t x y = shifted h.opens t y x := by
      rw [shifted_apply,shifted_apply,real_inner_comm (valL h.opens y),real_inner_comm (gradL h.opens y)]
    rw [hy,hsym,map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [map_smul]
    rw [smul_eq_mul,hsym]
    exact mul_eq_zero_of_right _ (he i w)
  have hcmp := comparison hF h.bounded ht0.le u y hu hc
    (continuous_const.mul (shelter_cont k a)) hn hsmall
    ((shelter_harmonic h.bounded ht a).mul (R * W a)) hweak
  rw [hy] at hcmp
  filter_upwards [hcmp, value_sum (S := S) c e] with x hx hx'
  exact hx'.symm.trans_le hx
end


/-- The coefficients dual to the form error are still in the same band. -/
def coef {h : RegularData U} (M : Modes h) (t : ℝ) (x : X d) (i : ℕ) :=
  (1 + t * eigenvalue U i) * M.φ i x

theorem coef_estimate {g : ℝ → ℝ} (hf : FaberKrahn d g)
    {h : RegularData U} (M : Modes h) (S : Finset ℕ) (ht : 0 < t)
    (hS : ∀ i ∈ S, t * eigenvalue U i ≤ 1) (a : X d) (ha : a ∈ U) :
    Real.sqrt (∑ i ∈ S, coef M t a i ^ 2) ≤ 2 * Real.exp 1 * Real.sqrt (peak d t) := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  have hp := peak_pos d ht
  rw [mul_pow,Real.sq_sqrt hp.le]
  calc
    _ ≤ 4 * diagSq M S a := by
      rw [diagSq,Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i hi
      rw [coef,mul_pow]
      have h0 := mul_nonneg ht.le (eigenvalue_nonneg h.dim h.isOpen h.nonempty i)
      exact mul_le_mul_of_nonneg_right
        (by nlinarith [hS i hi]) (sq_nonneg _)
    _ ≤ _ := by linarith [radius_upper hf M S a ha ht hS]

theorem diagonalize {f : U → X d → ℝ} {b : U → X d → ℝ} (hne : U.Nonempty)
    (hf : ∀ x, Continuous fun a => f a x) (hb : ∀ x, Continuous fun a => b a x)
    (he : ∀ a, ∀ᵐ x ∂volume.restrict U, f a x ≤ b a x) :
    ∀ᵐ x ∂volume.restrict U, ∀ a, f a x ≤ b a x := by
  have : Nonempty U := hne.to_subtype
  filter_upwards [ae_all_iff.mpr fun n => he (denseSeq U n)] with x hx
  exact fun a => (denseRange_denseSeq U).induction_on a (isClosed_le (hf x) (hb x)) hx

section
variable {h : RegularData U} {M : Modes h} {v : ℕ → Dom h.opens} {S : Finset ℕ} {W : X d → ℝ}

theorem pointwise_error (hw : WeakBasis M v) (hF : F ≤ h.opens)
    (hk : 0 < k) (ht : t*k^2 = 1) (ht0 : 0 < t) (hW : Weight k W)
    (hcut : cut M S W ⊆ (F : Set (X d))) (z : ℕ → Dom F)
    (he : ∀ i (w : Dom F), shifted h.opens t (v i - W1p0.extendByZeroL hF (z i))
      (W1p0.extendByZeroL hF w) = 0)
    {R : ℝ} (hR : ∀ a ∈ U, Real.sqrt (∑ i ∈ S, coef M t a i ^ 2) ≤ R) :
    ∀ᵐ x ∂volume.restrict U,
      (∑ i ∈ S, coef M t x i * valL h.opens (v i - W1p0.extendByZeroL hF (z i)) x) ≤
        R * (2*d) * W x := by
  let e := fun i => v i - W1p0.extendByZeroL hF (z i)
  let f := fun (a : U) (x : X d) => ∑ i ∈ S, coef M t a i * valL h.opens (e i) x
  let b := fun (a : U) (x : X d) => R * W a * shelter k a x
  have hf (x) : Continuous (fun a => f a x) := by
    apply continuous_finsetSum
    intro i _
    exact (continuous_const.mul (continuousOn_iff_continuous_domRestrict.mp
      (M.smooth i).continuousOn)).mul continuous_const
  have hb (x) : Continuous (fun a => b a x) :=
    (continuous_const.mul (hW.cont.comp continuous_subtypeVal)).mul
      ((shelter_center k x).comp continuous_subtypeVal)
  have hc := diagonalize (f := f) (b := b) h.nonempty hf hb fun a =>
    directional hw hF hk ht ht0 hW hcut z he (coef M t a) a (hR a a.property)
  filter_upwards [hc,ae_restrict_mem h.isOpen.measurableSet] with x hx hxU
  refine (hx ⟨x,hxU⟩).trans (le_of_eq ?_)
  dsimp [b]
  rw [shelter_self]
  ring


theorem error_pair (hw : WeakBasis M v) (hF : F ≤ h.opens)
    (z : ℕ → Dom F)
    (he : ∀ i (w : Dom F), shifted h.opens t (v i - W1p0.extendByZeroL hF (z i))
      (W1p0.extendByZeroL hF w) = 0) (i : ℕ) :
    let e := v i - W1p0.extendByZeroL hF (z i)
    let g := fun x => coef M t x i * valL h.opens e x
    IntegrableOn g U ∧ shifted h.opens t e e = ∫ x in U, g x := by
  intro e g
  have hpair : shifted h.opens t e e =
      (1+t*eigenvalue U i) * ⟪valL h.opens (v i),valL h.opens e⟫_ℝ := by
    have heq : shifted h.opens t e e = shifted h.opens t e (v i) := by
      conv_lhs => rhs; unfold e
      rw [map_sub,show shifted h.opens t e (W1p0.extendByZeroL hF (z i)) = 0 from he i (z i),sub_zero]
    rw [heq,shifted_apply,real_inner_comm (gradL h.opens (v i)),hw.weak i,
      real_inner_comm (valL h.opens (v i))]
    ring
  let u := valL h.opens (v i)
  let w := valL h.opens e
  have hg : (fun x => (1+t*eigenvalue U i) * ⟪u x,w x⟫_ℝ) =ᵐ[volume.restrict U] g := by
    filter_upwards [hw.smoothRep i] with x hx
    simp only [u,w,g,coef,Real.inner_apply,hx]
    ring
  refine ⟨((L2.integrable_inner (𝕜 := ℝ) u w).const_mul _).congr hg, ?_⟩
  rw [hpair, L2.inner_def,← integral_const_mul]
  exact integral_congr_ae hg

theorem error_total (hw : WeakBasis M v) (hF : F ≤ h.opens)
    (hk : 0 < k) (ht : t*k^2 = 1) (ht0 : 0 < t) (hW : Weight k W)
    (hcut : cut M S W ⊆ (F : Set (X d))) (z : ℕ → Dom F)
    (he : ∀ i (w : Dom F), shifted h.opens t (v i - W1p0.extendByZeroL hF (z i))
      (W1p0.extendByZeroL hF w) = 0)
    {R : ℝ} (hR : ∀ a ∈ U, Real.sqrt (∑ i ∈ S, coef M t a i ^ 2) ≤ R) :
    (∑ i ∈ S, shifted h.opens t (v i - W1p0.extendByZeroL hF (z i))
      (v i - W1p0.extendByZeroL hF (z i))) ≤ R * (2*d) * ∫ x in U, W x := by
  let g := fun (i : ℕ) (x : X d) => coef M t x i *
    valL h.opens (v i - W1p0.extendByZeroL hF (z i)) x
  have hi (i : ℕ) (_ : i ∈ S) : IntegrableOn (g i) U := (error_pair hw hF z he i).1
  have hsum : (∑ i ∈ S, shifted h.opens t (v i - W1p0.extendByZeroL hF (z i))
      (v i - W1p0.extendByZeroL hF (z i))) = ∑ i ∈ S, ∫ x in U, g i x :=
    Finset.sum_congr rfl fun i _ => (error_pair hw hF z he i).2
  rw [hsum, ← integral_finsetSum S hi, ← integral_const_mul]
  have hiW : IntegrableOn W U :=
    (hW.cont.continuousOn.integrableOn_compact h.bounded.isCompact_closure).mono_set subset_closure
  exact integral_mono_ae (integrable_finsetSum _ hi)
    (hiW.const_mul _) (pointwise_error hw hF hk ht ht0 hW hcut z he hR)

/-- Exact per-domain count loss. All ζ use the same threshold set. -/
theorem cut_count {g : ℝ → ℝ} (hf : FaberKrahn d g) (M : Modes h)
    (hk : 0 < k) (ht : t*k^2 = 1) (ht0 : 0 < t) (hW : Weight k W)
    {ζ : ℝ} (hζ : 0 < ζ) (hζ' : ζ < 1/2) :
    ζ * (N U (k^2) - N (cut M (band h (k^2)) W) ((1+ζ)^2*k^2)) ≤
        2 * Real.exp 1 * Real.sqrt (peak d t) * (2*d) * ∫ x in U, W x := by
  let S := band h (k^2)
  let F : Opens (X d) := ⟨cut M S W, cut_open M S hW.cont⟩
  have hF : F ≤ h.opens := fun _ hx => hx.1
  obtain ⟨v,hw⟩ := weak_basis M
  choose z he using fun i => replace_exists ht0 hF (v i)
  have hS (i) (hi : i ∈ S) : t * eigenvalue U i ≤ 1 :=
    (mul_le_mul_of_nonneg_left (mem_band.mp hi) ht0.le).trans ht.le
  exact (retention hw hF ht ht0 z hζ hζ').trans
    (error_total hw hF hk ht ht0 hW (S := S) (Subset.rfl) z he
      (coef_estimate hf M S ht0 hS))

end
end Packing.Extraction
