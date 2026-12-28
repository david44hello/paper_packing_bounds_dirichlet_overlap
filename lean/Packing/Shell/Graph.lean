-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - The Fourier shell estimates for nested domains in Section 2.
module
public import Packing.Shell.Basis

@[expose] public noncomputable section
open MeasureTheory Set Module
open scoped InnerProductSpace
namespace Packing.Shell
variable {d : ℕ} {t : ℝ}

open HeatDomain Filter
open scoped Topology ComplexConjugate ENNReal ContDiff
variable {S F : Set (X d)}

/-- A bounded continuous coefficient acts continuously on L². -/
theorem coeff_lp {E Y : Type} [NormedAddCommGroup E] [NormedAddCommGroup Y]
    [NormedSpace ℝ E] [NormedSpace ℝ Y]
    (b : X d → E → Y) (h : Continuous (Function.uncurry b))
    (hsub : ∀ x y z, b x (y-z) = b x y - b x z)
    (C : ℝ) (hc : 0 ≤ C) (S : Set (X d)) (hs : IsOpen S) (hh : ∀ x ∈ S, ∀ y, ‖b x y‖ ≤ C * ‖y‖) :
    ∃ T : Lp E 2 (volume.restrict S) → Lp Y 2 (volume.restrict S), Continuous T ∧
      ∀ f, (⇑(T f)) =ᵐ[volume.restrict S] fun x => b x (f x) := by
  have hm (f : Lp E 2 (volume.restrict S)) :
      MemLp (fun x => b x (f x)) 2 (volume.restrict S) :=
    (Lp.memLp f).of_le_mul
      (h.comp_aestronglyMeasurable (aestronglyMeasurable_id.prodMk (Lp.memLp f).aestronglyMeasurable))
      ((ae_restrict_mem hs.measurableSet).mono fun x hx => hh x hx (f x))
  let T := fun f => (hm f).toLp _
  refine ⟨T, ?_, fun f => (hm f).coeFn_toLp⟩
  apply LipschitzWith.continuous (K := ⟨C,hc⟩)
  apply lipschitzWith_iff_norm_sub_le.mpr
  intro f g
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [Lp.coeFn_sub (T f) (T g), Lp.coeFn_sub f g,
    (hm f).coeFn_toLp, (hm g).coeFn_toLp, ae_restrict_mem hs.measurableSet] with x h₁ h₂ hx hy hxS
  simp only [T] at *
  simp only [h₁,h₂,Pi.sub_apply,hx,hy, ← hsub]
  exact hh _ hxS _

theorem finite_restrict (hb : Bornology.IsBounded S) : IsFiniteMeasure (volume.restrict S) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact hb.measure_lt_top⟩

theorem cont_mem {E : Type} [NormedAddCommGroup E] (hb : Bornology.IsBounded S)
    {f : X d → E} (hf : Continuous f) : MemLp f 2 (volume.restrict S) := by
  rw [memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable]
  exact ((hf.norm.pow 2).continuousOn.integrableOn_compact hb.isCompact_closure).mono_set
    subset_closure

theorem cont_conj {φ : X d → ℂ} (hφ : Continuous φ) :
    Continuous (fun x => conj (φ x)) := by fun_prop

theorem integral_C (hb : Bornology.IsBounded S) :
    Continuous (fun f : Hspace S => ∫ x in S, f x) := by
  have ha := cont_mem hb (continuous_const (y := (1:ℂ)))
  let A := ha.toLp _
  have he (f : Hspace S) : (∫ x in S, f x) = ⟪A,f⟫_ℂ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [ha.coeFn_toLp] with x hx
    simp [A,hx,RCLike.inner_apply]
  simp_rw [he]
  fun_prop


theorem scalar_ibp (hfs : F ⊆ S) (i : Fin d) (u : testFunctions F)
    {φ : X d → ℂ} (hφ : ContDiff ℝ 1 φ) :
    (∫ x in S, φ x * realGrad u x i) =
      -∫ x in S, (u.val x : ℂ) * testGrad φ x i := by
  let e := EuclideanSpace.single i (1 : ℝ)
  let v : X d → ℂ := Complex.ofRealCLM ∘ u.val
  have hder (x) : fderiv ℝ v x e = realGrad u x i := by
    rw [show v = Complex.ofRealCLM ∘ u.val from rfl,
      Complex.ofRealCLM.fderiv_comp_left (u.property.1.differentiable (by simp) x)]
    rfl
  have hc : ContDiff ℝ 1 v :=
    Complex.ofRealCLM.contDiff.comp (u.property.1.of_le (by simp))
  have hk : HasCompactSupport v := u.property.2.1.comp_left Complex.ofReal_zero
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := φ) (g := v) (v := e)
    ((((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul hc.continuous).integrable_of_hasCompactSupport hk.mul_left)
    ((hφ.continuous.mul ((hc.continuous_fderiv one_ne_zero).clm_apply continuous_const)).integrable_of_hasCompactSupport (hk.fderiv_apply ℝ e).mul_left)
    ((hφ.continuous.mul hc.continuous).integrable_of_hasCompactSupport hk.mul_left)
    (fun x _ => hφ.differentiable one_ne_zero x) (fun x _ => hc.differentiable one_ne_zero x)
  simp_rw [hder, mul_comm (fderiv ℝ φ _ e)] at h
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero,
    setIntegral_eq_integral_of_forall_compl_eq_zero]
  · exact h
  · intro x hx
    simp [image_eq_zero_of_notMem_tsupport (show x ∉ tsupport u.val from
      fun hh => hx (hfs (u.property.2.2 hh)))]
  intro x hx
  have he : realGrad u x = 0 := Function.notMem_support.mp (fun hh =>
    hx (hfs (u.property.2.2 (grad_support u hh))))
  simp [he]

theorem graph_ibp (hb : Bornology.IsBounded S) (hfs : F ⊆ S)
    {z : Pair S} (hz : z ∈ graph F S)
    (i : Fin d) {φ : X d → ℂ} (hφ : ContDiff ℝ 1 φ) :
    (∫ x in S, φ x * z.2 x i) = -∫ x in S, z.1 x * testGrad φ x i := by
  let a := fun x => conj (φ x) • EuclideanSpace.single i (1:ℂ)
  have ha : MemLp a 2 (volume.restrict S) :=
    cont_mem hb ((cont_conj hφ.continuous).smul continuous_const)
  have hb' := cont_mem hb (cont_conj ((hφ.continuous_fderiv one_ne_zero).clm_apply
    (continuous_const (y := (EuclideanSpace.single i (1:ℝ))))))
  let A := ha.toLp _
  let B := hb'.toLp _
  have hA (g : Fields S) : ⟪A,g⟫_ℂ = ∫ x in S, φ x * g x i := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [ha.coeFn_toLp] with x hx
    simp [A,hx,a,inner_smul_left, EuclideanSpace.inner_single_left]
  have hB (u : Hspace S) : ⟪B,u⟫_ℂ = ∫ x in S, u x * testGrad φ x i := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hb'.coeFn_toLp] with x hx
    simp [B,hx,testGrad, RCLike.inner_apply]
  rw [← hA, ← hB]
  apply graph_induction (C := fun z : Pair S => ⟪A,z.2⟫_ℂ = -⟪B,z.1⟫_ℂ)
    (isClosed_eq (by fun_prop) (by fun_prop)) _ _ _ z hz
  · intro u
    rw [hA,hB]
    refine Eq.trans ?_ ((scalar_ibp hfs i u hφ).trans (congrArg Neg.neg ?_))
    · apply integral_congr_ae
      filter_upwards [grad_ae S u] with x hx
      simp [pairOf,hx]
    apply integral_congr_ae
    filter_upwards [value_ae S u] with x hx
    simp [pairOf,hx]
  · intro x y hx hy
    simp [inner_add_right,hx,hy]
    ring
  intro c x hx
  simp [inner_smul_right,hx]


theorem graph_grad (hs : IsOpen S) (hb : Bornology.IsBounded S) (hfs : F ⊆ S)
    {z : Pair S} (hz : z ∈ graph F S) :
    WeakGradient (S.indicator (⇑z.1)) (S.indicator (⇑z.2)) := by
  have := finite_restrict hb
  refine ⟨(integrable_indicator_iff hs.measurableSet).mpr ((Lp.memLp z.2).integrable (by norm_num)),
    (memLp_indicator_iff_restrict hs.measurableSet.nullMeasurableSet).mpr (Lp.memLp z.2),
    fun φ hφ => ?_⟩
  have hg : Continuous (testGrad φ) := by
    have hh := hφ.continuous_fderiv one_ne_zero
    unfold testGrad
    fun_prop
  have h1 : IntegrableOn (fun x => φ x • z.2 x) S :=
    memLp_one_iff_integrable.mp ((cont_mem hb hφ.continuous).smul (Lp.memLp z.2))
  have h2 : IntegrableOn (fun x => z.1 x • testGrad φ x) S :=
    memLp_one_iff_integrable.mp ((Lp.memLp z.1).smul (cont_mem hb hg))
  have he (x) : φ x • S.indicator (⇑z.2) x = S.indicator (fun y => φ y • z.2 y) x := by
    by_cases hx : x ∈ S <;> simp [hx]
  have he' (x) : S.indicator (⇑z.1) x • testGrad φ x = S.indicator (fun y => z.1 y • testGrad φ y) x := by
    by_cases hx : x ∈ S <;> simp [hx]
  simp_rw [he,he', integral_indicator hs.measurableSet]
  ext i
  let e := EuclideanSpace.single i (1:ℂ)
  have h' : ∀ y : Trial d, y i = ⟪e,y⟫_ℂ := fun y => by simp [e, EuclideanSpace.inner_single_left]
  rw [h',h', inner_neg_right, ← integral_inner h1, ← integral_inner h2]
  simpa [e, EuclideanSpace.inner_single_left] using graph_ibp hb hfs hz i hφ


theorem span_pair_decompose (S : Set (X d)) {z : Pair S}
    (hz : z ∈ Submodule.span ℂ (range (pairOf F S))) :
    ∃ u v : testFunctions F, z = pairOf F S u + Complex.I • pairOf F S v := by
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u,rfl⟩ := hx
    exact ⟨u,0,by ext <;> simp [pairOf]⟩
  | zero => exact ⟨0,0,by ext <;> simp [pairOf]⟩
  | add x y _ _ hx hy =>
    obtain ⟨u,v,rfl⟩ := hx
    obtain ⟨a,b,rfl⟩ := hy
    refine ⟨u+a,v+b,?_⟩
    apply Prod.ext <;> simp [pairOf,smul_add] <;> abel
  | smul c x _ hx =>
    obtain ⟨u,v,rfl⟩ := hx
    refine ⟨c.re • u - c.im • v,c.im • u + c.re • v,?_⟩
    have aux {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
        [IsScalarTower ℝ ℂ E] (x y : E) :
        c • (x + Complex.I • y) = c.re • x - c.im • y + Complex.I • (c.im • x + c.re • y) := by
      have he (r : ℝ) (z : E) : r • z = (r:ℂ) • z :=
        (IsScalarTower.algebraMap_smul ℂ r z).symm
      simp only [he]
      rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul]
      conv_lhs => rw [← Complex.re_add_im c]
      simp only [add_mul, mul_assoc, Complex.I_mul_I]
      module
    apply Prod.ext <;> simp [pairOf,aux]

theorem graph_to_tests (hb : Bornology.IsBounded S) (hfs : F ⊆ S)
    {z : Pair S} (hz : z ∈ graph F S) :
    (z.2, ∫ x in S, z.1 x) ∈ closure (testGraph F S) := by
  have hi : Continuous (fun z : Pair S => (z.2, ∫ x in S, z.1 x)) :=
    continuous_snd.prodMk ((integral_C hb).comp continuous_fst)
  have := finite_restrict hb
  have h (u : testFunctions F) : (∫ x in S, valueMap F S u x) = (mean u : ℂ) := by
    rw [integral_congr_ae (value_ae S u), integral_complex_ofReal,
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx =>
        image_eq_zero_of_notMem_tsupport (show x ∉ tsupport u.val from
          fun hh => hx (hfs (u.property.2.2 hh))))]
    rfl
  refine (closure_minimal (s := (Submodule.span ℂ (range (pairOf F S)) : Set (Pair S))) ?_
    (isClosed_closure.preimage hi)) hz
  intro y hy
  obtain ⟨u,v,rfl⟩ := span_pair_decompose S hy
  apply subset_closure
  refine ⟨u,v,?_⟩
  have ha := integral_congr_ae (Lp.coeFn_add (valueMap F S u) (Complex.I • valueMap F S v))
  rw [integral_add' ((Lp.memLp _).integrable (by norm_num)) ((Lp.memLp _).integrable (by norm_num)),
    integral_congr_ae (Lp.coeFn_smul Complex.I (valueMap F S v))] at ha
  simp only [Pi.smul_apply, integral_const_mul,h,smul_eq_mul] at ha
  exact Prod.ext rfl ha

end Packing.Shell
