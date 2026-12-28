-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - The Fourier shell estimates for nested domains in Section 2.
module
public import Packing.Shell.Field
import TauCeti.MeasureTheory.Function.Lp.Norm

@[expose] public noncomputable section
open MeasureTheory Set Module
open scoped InnerProductSpace
namespace Packing.Shell
variable {d : ℕ} {t : ℝ}

open HeatDomain Filter
open scoped Topology ComplexConjugate ENNReal ContDiff

variable {S F : Set (X d)}

abbrev Fields (S : Set (X d)) := Lp (Trial d) 2 (volume.restrict S)

def realGrad (u : testFunctions F) (x : X d) : Trial d :=
  WithLp.toLp 2 fun i => (fderiv ℝ u.val x (EuclideanSpace.single i 1) : ℂ)

theorem grad_cont (u : testFunctions F) : Continuous (realGrad u) := by
  have h := u.property.1.continuous_fderiv (by simp)
  unfold realGrad
  fun_prop

theorem grad_support (u : testFunctions F) :
    Function.support (realGrad u) ⊆ tsupport u.val := by
  intro x hx
  by_contra h
  apply hx
  ext i
  simp [realGrad, fderiv_of_notMem_tsupport (𝕜 := ℝ) h]

theorem grad_mem (S : Set (X d)) (u : testFunctions F) :
    MemLp (realGrad u) 2 (volume.restrict S) := by
  have h := u.property.2.1.of_isClosed_subset (isClosed_tsupport (realGrad u))
    (closure_minimal (grad_support u) isClosed_closure)
  exact ((grad_cont u).memLp_of_hasCompactSupport h).restrict S

def gradMap (F S : Set (X d)) : testFunctions F →ₗ[ℝ] Fields S where
  toFun u := (grad_mem S u).toLp _
  map_add' u v := by
    apply Lp.ext
    refine ((grad_mem S (u+v)).coeFn_toLp.trans ?_).trans (Lp.coeFn_add _ _).symm
    filter_upwards [(grad_mem S u).coeFn_toLp, (grad_mem S v).coeFn_toLp] with x hu hv
    have h1 := u.property.1.differentiable (by simp) x
    have h2 := v.property.1.differentiable (by simp) x
    ext i
    simp [hu,hv,realGrad, fderiv_add h1 h2]
  map_smul' c u := by
    apply Lp.ext
    refine ((grad_mem S (c • u)).coeFn_toLp.trans ?_).trans (Lp.coeFn_smul _ _).symm
    filter_upwards [(grad_mem S u).coeFn_toLp] with x hu
    have h1 := u.property.1.differentiable (by simp) x
    ext i
    simp [hu,realGrad, fderiv_const_smul h1, Complex.real_smul]

theorem grad_energy (hfs : F ⊆ S) (u : testFunctions F) :
    ‖gradMap F S u‖^2 = energy u.val := by
  rw [Lp.norm_def, ← integral_norm_sq_eq_toReal_eLpNorm_sq (Lp.memLp _).aestronglyMeasurable]
  have h : (⇑(gradMap F S u)) =ᵐ[volume.restrict S] realGrad u := (grad_mem S u).coeFn_toLp
  calc
    _ = ∫ x in S, ‖realGrad u x‖^2 :=
      integral_congr_ae (h.mono fun _ hx => by rw [hx])
    _ = ∫ x, ‖realGrad u x‖^2 := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      have he : realGrad u x = 0 := Function.notMem_support.mp
        (fun hm => hx (hfs (u.property.2.2 (grad_support u hm))))
      simp [he]
    _ = _ := by
      unfold energy
      congr 1
      ext x
      rw [PiLp.norm_sq_eq_of_L2]
      simp [realGrad, Real.norm_eq_abs]

def probe (i : Fin d) (x : X d) : Trial d := EuclideanSpace.single i (x i : ℂ)

theorem probe_mem (hb : Bornology.IsBounded S) (i : Fin d) :
    MemLp (probe i) 2 (volume.restrict S) := by
  have hc : Continuous (probe i) := by
    have he : probe i = fun x => (x i : ℂ) • EuclideanSpace.single i (1 : ℂ) := by
      ext x j
      by_cases hij : i = j <;> simp [probe, hij]
    rw [he]
    fun_prop
  rw [memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable]
  exact ((hc.norm.pow 2).continuousOn.integrableOn_compact hb.isCompact_closure).mono_set
    subset_closure

def probeField (hb : Bornology.IsBounded S) (i : Fin d) : Fields S :=
  (probe_mem hb i).toLp _

def mean (u : testFunctions F) := ∫ x, u.val x

theorem probe_pairing (hb : Bornology.IsBounded S) (hfs : F ⊆ S) (i : Fin d)
    (u : testFunctions F) : ⟪gradMap F S u, probeField hb i⟫_ℂ = -(mean u : ℂ) := by
  let e := EuclideanSpace.single i (1:ℝ)
  let a : X d →L[ℝ] ℝ := innerSL ℝ e
  have hat (x) : a x = x i := by simp [a,e,EuclideanSpace.inner_single_left]
  have hder (x) : fderiv ℝ a x e = 1 := by
    rw [a.hasFDerivAt.fderiv, hat]
    simp [e]
  have hc := u.property.1.continuous
  have hk := u.property.2.1
  have hg := u.property.1.continuous_fderiv (by simp)
  have hi : Integrable (fun x => a x * fderiv ℝ u.val x e) :=
    (a.continuous.mul (hg.clm_apply continuous_const)).integrable_of_hasCompactSupport
      ((hk.fderiv_apply ℝ e).mul_left)
  have hh : (∫ x, a x * fderiv ℝ u.val x e) = -mean u := by
    have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (f := ⇑a) (g := u.val) (v := e) (by
        simp_rw [hder, one_mul]
        exact hc.integrable_of_hasCompactSupport hk) hi
      ((a.continuous.mul hc).integrable_of_hasCompactSupport hk.mul_left)
      (fun x _ => a.differentiableAt) (fun x _ => u.property.1.differentiable (by simp) x)
    simpa only [hder, one_mul, mean] using h
  rw [L2.inner_def, ← Complex.ofReal_neg, ← hh, ← integral_complex_ofReal]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := S) (f := fun x => ((a x * fderiv ℝ u.val x e : ℝ) : ℂ)) (fun x hx => by
      simp [fderiv_of_notMem_tsupport (𝕜 := ℝ) (show x ∉ tsupport u.val from
        fun h => hx (hfs (u.property.2.2 h)))])]
  refine integral_congr_ae ?_
  have hu : (⇑(gradMap F S u)) =ᵐ[volume.restrict S] realGrad u := (grad_mem S u).coeFn_toLp
  have hp : (⇑(probeField hb i)) =ᵐ[volume.restrict S] probe i := (probe_mem hb i).coeFn_toLp
  filter_upwards [hu,hp] with x hx hy
  rw [hx,hy]
  simp [probe, realGrad, EuclideanSpace.inner_single_right, hat, e]


theorem torsion_nonnegative (F : Set (X d)) : 0 ≤ torsion F := by
  apply Real.sSup_nonneg
  rintro _ ⟨u, _, rfl⟩
  exact div_nonneg (sq_nonneg _) (integral_nonneg fun _ =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _)

private theorem bound_grad (hb : Bornology.IsBounded S) (hfs : F ⊆ S) (i : Fin d)
    (u : testFunctions F) :
    (mean u)^2 ≤ torsion F * ‖gradMap F S u‖^2 := by
  have h (v : testFunctions F) :
      (mean v)^2 ≤ ‖probeField hb i‖^2 * ‖gradMap F S v‖^2 := by
    have hh := norm_inner_le_norm (𝕜 := ℂ) (gradMap F S v) (probeField hb i)
    rw [probe_pairing hb hfs i v, norm_neg, Complex.norm_real, Real.norm_eq_abs] at hh
    simpa only [sq_abs, mul_pow, mul_comm] using pow_le_pow_left₀ (abs_nonneg _) hh 2
  have ht : BddAbove ((fun w : X d → ℝ => (∫ x, w x)^2 / energy w) ''
      (testFunctions F : Set (X d → ℝ))) := by
    refine ⟨‖probeField hb i‖^2, ?_⟩
    rintro _ ⟨w,hw,rfl⟩
    let v : testFunctions F := ⟨w, hw⟩
    change (mean v)^2 / energy v.val ≤ _
    rw [← grad_energy hfs]
    rcases (sq_nonneg ‖gradMap F S v‖).eq_or_lt with he|he
    · rw [← he, div_zero]
      exact sq_nonneg _
    exact (div_le_iff₀ he).mpr (h v)
  rcases (sq_nonneg ‖gradMap F S u‖).eq_or_lt with he|he
  · simpa only [← he, mul_zero] using h u
  rw [← div_le_iff₀ he, grad_energy hfs]
  exact le_csSup ht ⟨u.val, u.property, rfl⟩

theorem grad_real (u v : testFunctions F) :
    (⟪gradMap F S u,gradMap F S v⟫_ℂ).im = 0 := by
  suffices conj ⟪gradMap F S u, gradMap F S v⟫_ℂ = ⟪gradMap F S u,gradMap F S v⟫_ℂ by
    have h := congrArg Complex.im this
    rw [Complex.conj_im] at h
    linarith
  rw [L2.inner_def, ← integral_conj]
  apply integral_congr_ae
  have hu : (⇑(gradMap F S u)) =ᵐ[volume.restrict S] realGrad u := (grad_mem S u).coeFn_toLp
  have hv : (⇑(gradMap F S v)) =ᵐ[volume.restrict S] realGrad v := (grad_mem S v).coeFn_toLp
  filter_upwards [hu,hv] with x hx hy
  rw [hx,hy]
  simp [PiLp.inner_apply, realGrad, RCLike.inner_apply]

private theorem project_real {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (s : Set E) (P : E) {T : ℝ} (ht : 0 ≤ T) (hz : 0 ∈ s)
    (ha : ∀ x ∈ s, ∀ y ∈ s, x+y ∈ s)
    (hc : ∀ (r : ℝ) x, x ∈ s → (r:ℂ) • x ∈ s)
    (hreal : ∀ x ∈ s, ∀ y ∈ s, (⟪x,y⟫_ℂ).im = 0)
    (hp : ∀ x ∈ s, (⟪x,P⟫_ℂ).im = 0)
    (hbd : ∀ x ∈ s, (⟪x,P⟫_ℂ).re^2 ≤ T * ‖x‖^2) :
    ∃ H : E, ‖H‖^2 ≤ T ∧ ∀ x ∈ s, ⟪x,H⟫_ℂ = ⟪x,P⟫_ℂ := by
  let _ := InnerProductSpace.rclikeToReal ℂ E
  let W : Submodule ℝ E :=
    { carrier := s, zero_mem' := hz, add_mem' := fun hx hy => ha _ hx _ hy,
      smul_mem' := fun c x hx => hc c x hx }
  let U := W.topologicalClosure
  have : CompleteSpace U := W.isClosed_topologicalClosure.completeSpace_coe
  let H := U.starProjection P
  have hh : H ∈ U := U.starProjection_apply_mem P
  have he (g : E) (hg : g ∈ U) : ⟪g,P⟫_ℝ = ⟪g,H⟫_ℝ := by
    apply sub_eq_zero.mp
    rw [← inner_sub_right]
    exact inner_eq_zero_symm.mp (Submodule.starProjection_inner_eq_zero P g hg)
  refine ⟨H, ?_, ?_⟩
  · have hB : (U : Set E) ⊆ {g : E | ⟪g,P⟫_ℝ^2 ≤ T * ‖g‖^2} :=
      closure_minimal (fun g hg => hbd g hg)
        (isClosed_le ((continuous_id.inner continuous_const).pow 2)
          (continuous_const.mul (continuous_norm.pow 2)))
    have h : ⟪H,P⟫_ℝ^2 ≤ T * ‖H‖^2 := hB hh
    rw [he H hh, real_inner_self_eq_norm_sq] at h
    rcases (sq_nonneg ‖H‖).eq_or_lt with h0|h0
    · exact h0.symm.le.trans ht
    nlinarith
  intro x hx
  have hi : (U : Set E) ⊆ {g : E | (⟪x,g⟫_ℂ).im = 0} :=
    closure_minimal (fun g hg => hreal x hx g hg) (isClosed_eq (by fun_prop) continuous_const)
  exact Complex.ext (he x (W.le_topologicalClosure hx)).symm
    ((show (⟪x,H⟫_ℂ).im = 0 from hi hh).trans (hp x hx).symm)

/-- Project the elementary divergence-one field onto the closure of smooth
real gradients. The resulting field has energy at most Core's variational
torsion, even when F is empty. -/
theorem project_field (hd : 2 ≤ d) (hb : Bornology.IsBounded S) (hfs : F ⊆ S) :
    ∃ H : Fields S, ‖H‖^2 ≤ torsion F ∧
      ∀ u : testFunctions F, ⟪gradMap F S u,H⟫_ℂ = -(mean u : ℂ) := by
  let i : Fin d := ⟨0, by omega⟩
  let W := LinearMap.range (gradMap F S)
  have hp : ∀ x ∈ W, (⟪x,probeField hb i⟫_ℂ).im = 0 := by
    rintro _ ⟨u,rfl⟩
    rw [probe_pairing hb hfs]
    simp
  have hreal : ∀ x ∈ W, ∀ y ∈ W, (⟪x,y⟫_ℂ).im = 0 := by
    rintro _ ⟨u,rfl⟩ _ ⟨v,rfl⟩
    exact grad_real u v
  have hbd : ∀ x ∈ W, (⟪x,probeField hb i⟫_ℂ).re^2 ≤ torsion F * ‖x‖^2 := by
    rintro _ ⟨u,rfl⟩
    rw [probe_pairing hb hfs]
    simpa using bound_grad hb hfs i u
  obtain ⟨H,hh,h⟩ := project_real (W : Set (Fields S)) (probeField hb i)
    (torsion_nonnegative F) W.zero_mem (fun _ hx _ hy => W.add_mem hx hy)
    (fun r x hx => by rw [Complex.coe_smul]; exact W.smul_mem r hx) hreal hp hbd
  exact ⟨H, hh, fun u => (h _ ⟨u,rfl⟩).trans (probe_pairing hb hfs i u)⟩


/-- The two components record the gradient on S and the mean of a smooth
test supported in F. Closure is enough for the divergence pairing. -/
def testGraph (F S : Set (X d)) : Set (Fields S × ℂ) :=
  {z | ∃ u v : testFunctions F, z =
    (gradMap F S u + Complex.I • gradMap F S v, (mean u : ℂ) + Complex.I * mean v)}

/-- Zero trace for the modulated modes, expressed through the gradient and
mean convergence actually used. Both components come from the same tests. -/
def DirichletTests (M : DomainModes F S t) : Prop :=
  ∀ v p, ∃ (G : X d → Trial d) (g : Fields S),
    WeakGradient (tested S (M.first v) p) G ∧ (⇑g) =ᵐ[volume.restrict S] G ∧
    (g, ∫ x, tested S (M.first v) p x) ∈ closure (testGraph F S)

theorem pass_tests {H : Fields S}
    (hH : ∀ u : testFunctions F, ⟪gradMap F S u,H⟫_ℂ = -(mean u : ℂ))
    {g : Fields S} {a : ℂ} (h : (g,a) ∈ closure (testGraph F S)) :
    ⟪g,H⟫_ℂ = -conj a := by
  have hsub : closure (testGraph F S) ⊆ {z : Fields S × ℂ | ⟪z.1,H⟫_ℂ = -conj z.2} := by
    apply closure_minimal _ (isClosed_eq (by fun_prop) (by fun_prop))
    rintro z ⟨u,v,rfl⟩
    simp only [mem_ofPred_eq, inner_add_left, inner_smul_left, hH, map_add, map_mul,
      Complex.conj_I, Complex.conj_ofReal]
    ring
  exact hsub h

theorem field_from_tests {M : DomainModes F S t} (hd : 2 ≤ d) (hs : IsOpen S)
    (hb : Bornology.IsBounded S) (hfs : F ⊆ S) (htest : DirichletTests M) :
    ∃ H : X d → Trial d, WeakPairing (M.toModes hs hb) H ∧ (∫ x, ‖H x‖^2) ≤ torsion F := by
  obtain ⟨H,henergy,hH⟩ := project_field hd hb hfs
  have hfin : IsFiniteMeasure (volume.restrict S) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hb.measure_lt_top⟩
  have h₂ : MemLp (S.indicator (⇑H)) 2 :=
    (memLp_indicator_iff_restrict hs.measurableSet.nullMeasurableSet).mpr (Lp.memLp H)
  have h₁ : Integrable (S.indicator (⇑H)) :=
    (integrable_indicator_iff hs.measurableSet).mpr ((Lp.memLp H).integrable (by norm_num))
  refine ⟨S.indicator (⇑H), ⟨h₁,h₂,?_⟩, ?_⟩
  · intro v p
    obtain ⟨G,g,hg,he,hz⟩ := htest v p
    refine ⟨G,hg,?_⟩
    refine Eq.trans ?_ (pass_tests hH hz)
    rw [L2.inner_def, ← integral_indicator hs.measurableSet]
    apply integral_congr_ae
    filter_upwards [(ae_restrict_iff' hs.measurableSet).mp he] with x hx
    by_cases hm : x ∈ S
    · simp only [indicator_of_mem hm, hx hm]
    simp [indicator_of_notMem hm]
  rwa [integral_norm_sq_eq_toReal_eLpNorm_sq h₂.aestronglyMeasurable,
    eLpNorm_indicator_eq_eLpNorm_restrict hs.measurableSet.nullMeasurableSet, ← Lp.norm_def]

end Packing.Shell
