-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.20 - Fourier shell estimates for nested domains using direct frequency-ball bounds.
module
public import Packing.Core
public import Packing.Estimates
public import Packing.Shell.Modulate
public import Packing.Shell.Chords

@[expose] public noncomputable section
open MeasureTheory Set Module
open scoped InnerProductSpace
namespace Packing.Shell
variable {d : ℕ} {t : ℝ}

theorem divergence_bound (H : X d → Trial d) (ξ : X d) :
    power (divergence H) ξ ≤ ‖ξ‖^2 * ‖H ξ‖^2 := by
  rw [power, divergence, norm_mul, Complex.norm_I, one_mul, ← freq_norm_sq ξ, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) _

theorem integrate_divergence (hd : 2 ≤ d) (ht : 0 < t) (ht' : t < 1/32)
    {H : X d → Trial d} (hm : Measurable (divergence H))
    (hi : Integrable (fun ξ => ‖H ξ‖^2)) :
    Integrable (fun ξ => power (divergence H) ξ * J t ξ) ∧
    (∫ ξ, power (divergence H) ξ * J t ξ) ≤
      8 * angularConst d * t * psi d t * ∫ ξ, ‖H ξ‖^2 := by
  have hb (ξ) : power (divergence H) ξ * J t ξ ≤
      8 * angularConst d * t * psi d t * ‖H ξ‖^2 := by
    have h := mul_le_mul_of_nonneg_right (divergence_bound H ξ) (J_nonneg ht ξ)
    linarith [mul_le_mul_of_nonneg_right (J_uniform hd ht ht' ξ) (sq_nonneg ‖H ξ‖)]
  have h₁ := hi.const_mul (8 * angularConst d * t * psi d t)
  have h₂ : Integrable (fun ξ => power (divergence H) ξ * J t ξ) := by
    refine h₁.mono' (((hm.norm.pow_const 2).mul (J_measurable ht)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ξ => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (show 0 ≤ power (divergence H) ξ from sq_nonneg _)
      (J_nonneg ht ξ))]
    exact hb ξ
  exact ⟨h₂, (integral_mono h₂ h₁ hb).trans_eq (integral_const_mul _ _)⟩

variable {F S : Set (X d)}

/-- Theorem 2.1, nested version for fixed domains, given Fourier modes
and the torsional divergence identity. -/
theorem torsion_nested (hd : 2 ≤ d) (ht : 0 < t) (ht' : t < 1/32)
    (D : Spectral F S t) (H : X d → Trial d) (hm : Measurable (divergence H))
    (hi : Integrable (fun ξ => ‖H ξ‖^2))
    (he : (∫ ξ, ‖H ξ‖^2) ≤ torsion F) (hr : Reproduces D (divergence H)) :
    N F 1 ≤ N S (1-t) + deficit S (1-t) / t +
      (80 * angularConst d) * t * psi d t * torsion F := by
  obtain ⟨h₁,h₂⟩ := integrate_divergence hd ht ht' hm hi
  have hA := angularConst_pos d
  have hp := ht.trans_le (psi_ge ht ht' d)
  have h₃ := mul_le_mul_of_nonneg_left he
    (show 0 ≤ 8 * angularConst d * t * psi d t by positivity)
  linarith [kernel_bound ht ht' (ramp_integral hd) hr hm h₁]

theorem chords_nonneg {m : ℕ} (P : Fin m → Set (X d)) (e : Fin m → X d) :
    0 ≤ chords P e :=
  Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => ENNReal.toReal_nonneg

/-- Theorem 2.1, first conclusion only. -/
theorem torsion_bound (hd : 2 ≤ d) :
    TorsionBound d (80 * angularConst d) := by
  intro F S hf hbf hs hbs hfs t ht ht'
  obtain ⟨M,htest⟩ := torsion_modes hd hf hbf hs hbs hfs t
  obtain ⟨H,hp,he⟩ := field_from_tests hd hs hbs hfs htest
  let D := M.toModes hs hbs
  obtain ⟨hi,hh⟩ := field_energy H hp.1 hp.2.1
  exact torsion_nested hd ht ht' (D.spectral hd hs hbs) (fieldTransform H)
    (measure_field H hp.1) hi (hh.trans he) (D.reproduces hd hs hbs (hp.identity hs hbs))

theorem exists_torsion_bound (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ TorsionBound d C :=
  ⟨_, mul_pos (by norm_num) (angularConst_pos _), torsion_bound hd⟩

/-- Direct frequency-ball version of the nested chord estimate. No smoothing
hypothesis. H is the physical field, including its zero extension. -/
theorem chord_of_ball_growth {m : ℕ} {P : Fin m → Set (X d)} {e : Fin m → X d}
    (hd : 2 ≤ d) (ht : 0 < t) (ht' : t < 1/32)
    (hs : IsOpen S) (hb : Bornology.IsBounded S)
    {M : Modes F S t} {H : X d → Trial d} (hw : WeakPairing M H)
    {C : ℝ} (hc : 0 < C)
    (hg : BallGrowth (C * chords P e) (power (divergence (fieldTransform H)))) :
    N F 1 ≤ N S (1-t) + deficit S (1-t) / t +
      (660 * C * angularConst d) * t * chordRate d t * chords P e := by
  have hnonneg := chords_nonneg P e
  obtain ⟨h₁,h₂⟩ := integrate_growth (f := power (divergence (fieldTransform H)))
    hd ht ht' (fun _ => sq_nonneg _) hg (by positivity)
  have hr := M.reproduces hd hs hb (hw.identity hs hb)
  linarith [kernel_bound ht ht' (ramp_integral hd) hr (measure_field H hw.1) h₁]

/-- The input for the direct version may depend on the enclosing set and the
cutoff. The constant C is uniform in both and in all pieces and directions. -/
def ChordBallInputs (d : ℕ) (C : ℝ) : Prop :=
  ∀ {m : ℕ} {F S : Set (X d)} {P : Fin m → Set (X d)} {e : Fin m → X d},
  pieces F P e → IsOpen S → Bornology.IsBounded S → F ⊆ S →
  ∀ {t : ℝ}, 0 < t → t < 1/32 →
    ∃ (M : Modes F S t) (H : X d → Trial d),
      WeakPairing M H ∧ BallGrowth (C * chords P e) (power (divergence (fieldTransform H)))

theorem chord_bound_of_ball_growth (hd : 2 ≤ d) {C : ℝ} (hc : 0 < C) (h : ChordBallInputs d C) :
    ChordBound d (660 * C * angularConst d) := by
  intro m F S P e hp hs hb hfs t ht ht'
  obtain ⟨_,_,hw,hg⟩ := h hp hs hb hfs ht ht'
  exact chord_of_ball_growth hd ht ht' hs hb hw hc hg

theorem exists_chord_bound_of_ball_growth (hd : 2 ≤ d)
    (h : ∃ C : ℝ, 0 < C ∧ ChordBallInputs d C) :
    ∃ C : ℝ, 0 < C ∧ ChordBound d C := by
  obtain ⟨C,hc,h⟩ := h
  have := angularConst_pos d
  exact ⟨_, by positivity, chord_bound_of_ball_growth hd hc h⟩

/-- Test div H = 1 only against real compact smooth functions on F.
Integration is over the whole ambient space, with no support condition on H. -/
def UnitDivergence (F : Set (X d)) (H : X d → Trial d) : Prop :=
  ∀ u : HeatDomain.testFunctions F, (∫ x, ⟪realGrad u x, H x⟫_ℂ) = -(mean u : ℂ)

/-- Recover weak pairing on the entire counted space from compact smooth
real tests. The gradient of each modulated mode is represented by a
zero-extended field, so behavior of H outside S is immaterial. -/
theorem pairing_of_smooth_tests (hd : 2 ≤ d) (hf : IsOpen F) (hbf : Bornology.IsBounded F)
    (hs : IsOpen S) (hb : Bornology.IsBounded S) (hfs : F ⊆ S) (t : ℝ)
    {H : X d → Trial d} (hi : Integrable H) (hl : MemLp H 2) (hu : UnitDivergence F H) :
    ∃ M : Modes F S t, WeakPairing M H := by
  obtain ⟨M,hm⟩ := domain_modes hd hf hbf hs hb hfs t
  let A : Fields S := (hl.restrict S).toLp H
  have hA : (⇑A) =ᵐ[volume.restrict S] H := (hl.restrict S).coeFn_toLp
  have ha (u : HeatDomain.testFunctions F) : ⟪gradMap F S u,A⟫_ℂ = -(mean u : ℂ) := by
    rw [L2.inner_def, ← hu u]
    refine Eq.trans ?_ (setIntegral_eq_integral_of_forall_compl_eq_zero (s := S) ?_)
    · apply integral_congr_ae
      filter_upwards [grad_ae S u,hA] with x hx hy
      rw [hx,hy]
    intro x hx
    have he : realGrad u x = 0 := Function.notMem_support.mp
      (fun hh => hx (hfs (u.property.2.2 (grad_support u hh))))
    simp [he]
  refine ⟨M.toModes hs hb,hi,hl,fun v p => ?_⟩
  obtain ⟨g,hg⟩ := hm v
  obtain ⟨w,hw,he⟩ := mod_graph hs hb hg p
  have hx : S.indicator (⇑w.1) =ᵐ[volume] tested S (M.first v) p := by
    filter_upwards [(ae_restrict_iff' hs.measurableSet).mp he] with x h
    by_cases hx : x ∈ S
    · simp [tested,hx,h hx]
    simp [tested,hx]
  refine ⟨S.indicator (⇑w.2), ?_,?_⟩
  · obtain ⟨h₁,h₂,ht⟩ := graph_grad hs hb hfs hw
    refine ⟨h₁,h₂,fun φ hφ => (ht φ hφ).trans (congrArg Neg.neg ?_)⟩
    exact integral_congr_ae (hx.mono fun x h => by dsimp only; rw [h]; rfl)
  change _ = -starRingEnd ℂ (∫ x, tested S (M.first v) p x)
  rw [← integral_congr_ae hx,integral_indicator hs.measurableSet,
    ← pass_tests ha (graph_to_tests hb hfs hw), L2.inner_def,
    ← integral_indicator hs.measurableSet]
  refine integral_congr_ae ?_
  filter_upwards [(ae_restrict_iff' hs.measurableSet).mp hA] with x ha'
  by_cases h : x ∈ S
  · simp only [indicator_of_mem h, ha' h]
  simp [indicator_of_notMem h]

/-- Spatial inputs for Theorem 4.1, independent of the enclosing domain,
cutoff and spectral lists. -/
def ChordFieldInputs (d : ℕ) (C : ℝ) : Prop :=
  ∀ {m : ℕ} {F : Set (X d)} {P : Fin m → Set (X d)} {e : Fin m → X d}, pieces F P e →
    ∃ H : X d → Trial d, Integrable H ∧ MemLp H 2 ∧ UnitDivergence F H ∧
      BallGrowth (C * chords P e) (power (divergence (fieldTransform H)))

theorem chord_bound_of_fields (hd : 2 ≤ d) {C : ℝ} (hc : 0 < C) (h : ChordFieldInputs d C) :
    ChordBound d (660 * C * angularConst d) := by
  apply chord_bound_of_ball_growth hd hc
  intro m F S P e hp hs hb hfs t _ _
  obtain ⟨H,hi,hl,hu,hg⟩ := h hp
  have hf : IsOpen F := hp.2.2.symm ▸ isOpen_iUnion (fun i => (hp.1 i).1)
  obtain ⟨M,hm⟩ := pairing_of_smooth_tests hd hf (hb.subset hfs) hs hb hfs t hi hl hu
  exact ⟨M,H,hm,hg⟩

theorem exists_chord_bound_of_fields (hd : 2 ≤ d) (h : ∃ C : ℝ, 0 < C ∧ ChordFieldInputs d C) :
    ∃ C : ℝ, 0 < C ∧ ChordBound d C := by
  obtain ⟨C,hc,h⟩ := h
  have := angularConst_pos d
  exact ⟨_, by positivity, chord_bound_of_fields hd hc h⟩

/-- The scalar integration by parts identity suffices for a real-valued field. -/
theorem unitDivergence_of_real {H : X d → X d}
    (h : ∀ u : HeatDomain.testFunctions F,
      (∫ x, fderiv ℝ u.val x (H x)) = -∫ x, u.val x) :
    UnitDivergence F (fun x => freq (H x)) := by
  intro u
  have he (x : X d) : ⟪realGrad u x, freq (H x)⟫_ℂ = (fderiv ℝ u.val x (H x) : ℂ) := by
    conv_rhs => rw [← (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr (H x)]
    simp [map_sum, realGrad, freq, EuclideanSpace.basisFun_apply,
      EuclideanSpace.basisFun_repr, PiLp.inner_apply, RCLike.inner_apply]
  simp only [he, integral_complex_ofReal, h, Complex.ofReal_neg, mean]

/-- Lemma 2.2, (2.3) and (2.4). The space Y₀ is parametrized
isometrically by Trial M.k. The codimension here is relative to Y₀.
The physical-space realization is supplied by domain_modes. -/
theorem lemma_2_2 (hd : 2 ≤ d) (hs : IsOpen S) (hb : Bornology.IsBounded S)
    (ht : 0 < t) (ht' : t < 1/32) (M : Modes F S t) :
    let T := fun v => transform S (M.first (M.includeTrial v))
    (∀ {k : ℕ} (v : Fin k → Trial M.k), Orthonormal ℂ v →
      ∑ i, (∫ q, ramp t q * power (T (v i)) q) ≤ deficit S (1-t)) ∧
    ∃ W : Submodule ℂ (Trial M.k),
      (M.k : ℝ) ≤ deficit S (1-t) / t + finrank ℂ W ∧
      ∀ v ∈ W, ‖v‖^2 / 2 ≤ (∫ q in band d t, power (T v) q) ∧
        (∫ q, weight t q * power (T v) q) ≤ 5 * ‖v‖^2 :=
  ⟨fun v hv => (M.spectral hd hs hb).leakage ht ht' (ramp_integral hd) v hv,
    (M.spectral hd hs hb).select_codim ht ht' (ramp_integral hd)⟩

/-- Lemma 2.3. One positive constant suffices for all three estimates. -/
theorem lemma_2_3 (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ {t : ℝ}, 0 < t → t < 1/32 → ∀ ξ : X d,
      (4 < ‖ξ‖ → J t ξ ≤ C * t^2 / ‖ξ‖^2) ∧
      (0 < ‖ξ‖ → ‖ξ‖ ≤ 4 → J t ξ ≤ C * t * min 1
        (if d = 2 then Real.sqrt (t/‖ξ‖) else (t/‖ξ‖)*ell t)) ∧
      ‖ξ‖^2 * J t ξ ≤ C * t * psi d t := by
  refine ⟨8 * angularConst d, mul_pos (by norm_num) (angularConst_pos d),
    fun {t} ht ht' ξ => ⟨?_,?_,J_uniform hd ht ht' ξ⟩⟩
  · intro hx
    refine (J_large hd ht ht' hx).trans ?_
    gcongr
    linarith [angularConst_pos d]
  intro hx hx'
  have hl : 0 < ell t := zero_lt_one.trans_le (ell_ge ht ht')
  have hmin : 0 ≤ min 1 (if d = 2 then Real.sqrt (t/‖ξ‖) else (t/‖ξ‖)*ell t) := by
    split <;> positivity
  exact (J_near hd ht ht' hx hx').trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith [angularConst_pos d]) ht.le) hmin)

end Packing.Shell
