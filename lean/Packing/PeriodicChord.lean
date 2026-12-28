-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Periodic chord growth from the supported interval fields in section 6.
module
public import Packing.Core
public import Packing.PeriodicField
public import Packing.Isometries
public import Packing.BallEstimate
public import Packing.Pairing

@[expose] public noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace ContDiff
namespace Packing.PeriodicChord
open Filler PeriodicField

variable {d m n : ℕ} {R : ℝ}

/-- Index each piece by the copy and the original piece. The linear part
of the isometry transports the direction, so the chord lengths are unchanged. -/
theorem repeated_pieces {Z : Cell d} (hz : Z.U ⊆ Z.Q) (P : Places Z R n)
    {U : Fin m → Set (X d)} {e : Fin m → X d} (hp : pieces Z.U U e) :
    ∃ (V : Fin (n*m) → Set (X d)) (v : Fin (n*m) → X d),
      pieces (P.set Z.U) V v ∧ chords V v = n * chords U e := by
  let σ : Fin (n*m) ≃ Fin n × Fin m := finProdFinEquiv.symm
  let V (a : Fin n × Fin m) := P.move a.1 '' U a.2
  let v (a : Fin n × Fin m) := (P.move a.1).toRealLinearIsometryEquiv (e a.2)
  have hU (j : Fin m) : U j ⊆ Z.U := by
    rw [hp.2.2]
    exact subset_iUnion U j
  have hV (a) : V a ⊆ P.move a.1 '' Z.Q := image_mono ((hU a.2).trans hz)
  have hd : Pairwise (fun a b => Disjoint (V a) (V b)) := by
    rintro ⟨i,j⟩ ⟨k,l⟩ h
    by_cases hik : i = k
    · subst k
      exact disjoint_image_of_injective (P.move i).injective
        (hp.2.1 (show j ≠ l from fun hjl => h (by rw [hjl])))
    exact (P.disjoint hik).mono (hV (i,j)) (hV (k,l))
  refine ⟨V ∘ σ, v ∘ σ, ⟨?_, fun _ _ h => hd (σ.injective.ne h), ?_⟩, ?_⟩
  · intro a
    exact ⟨(P.move (σ a).1).toHomeomorph.isOpenMap _ (hp.1 (σ a).2).1,
      (cube_bounded d R).subset ((hV (σ a)).trans (P.inside _)),
      ((P.move (σ a).1).toRealLinearIsometryEquiv.norm_map _).trans (hp.1 (σ a).2).2.2⟩
  · ext x
    constructor
    · intro hx
      obtain ⟨i,y,hy,rfl⟩ := mem_iUnion.mp hx
      rw [hp.2.2] at hy
      obtain ⟨j,hj⟩ := mem_iUnion.mp hy
      refine mem_iUnion.mpr ⟨σ.symm (i,j), ?_⟩
      rw [Function.comp_apply, σ.apply_symm_apply]
      exact mem_image_of_mem (P.move i) hj
    intro hx
    obtain ⟨a,ha⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨(σ a).1, image_mono (hU (σ a).2) ha⟩
  · change (∑ a, chord (V (σ a)) (v (σ a))) = _
    rw [Equiv.sum_comp σ (fun a => chord (V a) (v a)), Fintype.sum_prod_type]
    have he (i : Fin n) (j : Fin m) : chord (V (i,j)) (v (i,j)) = chord (U j) (e j) :=
      motion_chord (P.move i) (hp.1 j).1 (e j)
    simp [he, chords]

section Fourier

variable {H G : X d → X d} {g : X d → ℝ}

private def phaseMap (R : ℝ) (l : Lattice d) : X d →L[ℝ] ℂ :=
  -Complex.I • (Complex.ofRealCLM.comp (innerSL ℝ (frequency R l)))

private theorem mode_exp (R : ℝ) (l : Lattice d) :
    mode R l = fun x => Complex.exp (phaseMap R l x) := by
  funext x
  simp [phaseMap, mode, wave]

private theorem mode_C1 (R : ℝ) (l : Lattice d) : ContDiff ℝ 1 (mode R l) := by
  rw [mode_exp]
  fun_prop

private theorem mode_derivative (R : ℝ) (l : Lattice d) (x v : X d) :
    fderiv ℝ (mode R l) x v =
      -Complex.I * ∑ i, (frequency R l i : ℂ) * (mode R l x * (v i : ℂ)) := by
  have h : HasFDerivAt (mode R l) (mode R l x • phaseMap R l) x := by
    rw [mode_exp]
    exact (phaseMap R l).hasFDerivAt.cexp
  rw [h.fderiv]
  change mode R l x * (-Complex.I * (⟪frequency R l, v⟫_ℝ : ℂ)) = _
  simp only [PiLp.inner_apply, Real.inner_apply, Complex.ofReal_sum, Complex.ofReal_mul,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem mode_integrable (hH : Integrable H) (R : ℝ) (l : Lattice d) (i : Fin d) :
    Integrable (fun x => mode R l x * (H x i : ℂ)) := by
  have hi : Integrable (fun x => H x i) :=
    (EuclideanSpace.proj i : X d →L[ℝ] ℝ).integrable_comp hH
  exact (hi.ofReal (𝕜 := ℂ)).bdd_mul (mode_C1 R l).continuous.aestronglyMeasurable
    (c := 1) (Filter.Eventually.of_forall fun x => by simp [mode, wave, Complex.norm_exp])

/-- With the negative exponential convention, the multiplier is positive i
times the frequency, and the coefficient includes the inverse period volume. -/
theorem coeff_of_weak_div (hG : Integrable G)
    (hdiv : ∀ φ : X d → ℂ, ContDiff ℝ 1 φ →
      (∫ x, fderiv ℝ φ x (G x)) = -(∫ x, g x • φ x)) (R : ℝ) (l : Lattice d) :
    divCoeff R (fun x => Shell.freq (G x)) l = average R (fun x => (g x : ℂ)) l := by
  have h := hdiv _ (mode_C1 R l)
  simp_rw [mode_derivative] at h
  rw [integral_const_mul, integral_finsetSum _ (fun i _ =>
    (mode_integrable hG R l i).const_mul (frequency R l i : ℂ)), neg_mul, neg_inj] at h
  have hm : moment R (fun x => (g x : ℂ)) l = ∫ x, g x • mode R l x := by
    apply integral_congr_ae
    filter_upwards with x
    rw [Complex.real_smul, mul_comm]
  unfold divCoeff Product.divCoeff PeriodicField.average
  rw [hm, ← h, mul_left_comm _ Complex.I, Finset.mul_sum _ _ (((R ^ d : ℝ) : ℂ)⁻¹)]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_const_mul]
  exact mul_left_comm _ _ _

private theorem coeff_sub (hH : Integrable H) (hG : Integrable G) (R : ℝ) (l : Lattice d) :
    divCoeff R (fun x => Shell.freq ((H-G) x)) l =
      divCoeff R (fun x => Shell.freq (H x)) l - divCoeff R (fun x => Shell.freq (G x)) l := by
  unfold divCoeff Product.divCoeff
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [← mul_sub]
  unfold PeriodicField.average moment
  simp only [Shell.freq, WithLp.ofLp_toLp, Pi.sub_apply, PiLp.sub_apply, Complex.ofReal_sub,
    mul_sub, integral_sub (mode_integrable hH R l i) (mode_integrable hG R l i)]

private theorem embed_support {S : Set (X d)} (hs : Function.support H ⊆ S) :
    Function.support (fun x => Shell.freq (H x)) ⊆ S := by
  intro x hx
  apply hs
  intro h
  apply hx
  ext i
  simp [h, Shell.freq]

private theorem scalar_energy (hR : 0 < R) (hg : MemLp g 2)
    (hs : Function.support g ⊆ cube d R) (s : Finset (Lattice d)) :
    R ^ d * ∑ l ∈ s, ‖average R (fun x => (g x : ℂ)) l‖ ^ 2 ≤ ∫ x, (g x)^2 := by
  have hc : MemLp (fun x => (g x : ℂ)) 2 := hg.ofReal
  have ht : Function.support (fun x => (g x : ℂ)) ⊆ cube d R := by
    intro x hx
    exact hs (show g x ≠ 0 from fun h => hx (by simp [h]))
  have h := sum_le_hasSum s (fun _ _ => sq_nonneg _) (hasSum_energy hR hc ht)
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs] at h
  exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ R ^ d)).trans_eq
    (mul_inv_cancel_left₀ (by positivity) _)

private theorem remainder_energy {r B : ℝ} {K : Lattice d → ℂ}
    (hR : 0 < R) (hr : 0 < r) (h : TorsionEnergy R K (B / r))
    (s : Finset (Lattice d)) (hs : ∀ l ∈ s, ‖frequency R l‖ ≤ r) :
    R ^ d * ∑ l ∈ s, ‖K l‖ ^ 2 ≤ r * B := by
  obtain ⟨a, ha, hk, hb⟩ := h
  calc
    _ ≤ R ^ d * ∑ l ∈ s, r ^ 2 * a l := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Finset.sum_le_sum fun l hl => (hk l).trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (hs l hl) 2) (ha l))
    _ = r ^ 2 * (R ^ d * ∑ l ∈ s, a l) := by rw [← Finset.mul_sum, mul_left_comm]
    _ ≤ r ^ 2 * (B / r) := mul_le_mul_of_nonneg_left (hb s) (sq_nonneg r)
    _ = r * B := by field_simp

private theorem combine {r B : ℝ} {K L : Lattice d → ℂ}
    (hR : 0 < R) (s : Finset (Lattice d))
    (hk : R ^ d * ∑ l ∈ s, ‖K l - L l‖ ^ 2 ≤ r * B)
    (hl : R ^ d * ∑ l ∈ s, ‖L l‖ ^ 2 ≤ r * B) :
    R ^ d * ∑ l ∈ s, ‖K l‖ ^ 2 ≤ 4 * B * r := by
  have hb (a b : ℂ) : ‖a‖ ^ 2 ≤ 2 * (‖a-b‖ ^ 2 + ‖b‖ ^ 2) := by
    have ht := norm_add_le (a-b) b
    rw [sub_add_cancel] at ht
    exact (pow_le_pow_left₀ (norm_nonneg _) ht 2).trans
      (by nlinarith [sq_nonneg (‖a-b‖ - ‖b‖)])
  have he := Finset.sum_le_sum (s := s) (fun l _ => hb (K l) (L l))
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at he
  refine (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ R ^ d)).trans ?_
  linarith

/-- The cutoff field G has a weak divergence g. Parseval for g and the
field energy estimate for H − G give equal upper bounds on the ball. -/
theorem ball_bound {r B : ℝ} (hR : 0 < R) (hr : 0 < r)
    (hH : Integrable H) (hH₂ : MemLp H 2) (hHs : Function.support H ⊆ cube d R)
    (hG : Integrable G) (hG₂ : MemLp G 2) (hGs : Function.support G ⊆ cube d R)
    (hg : MemLp g 2) (hgs : Function.support g ⊆ cube d R)
    (hdiv : ∀ φ : X d → ℂ, ContDiff ℝ 1 φ →
      (∫ x, fderiv ℝ φ x (G x)) = -(∫ x, g x • φ x))
    (hb : (∫ x, ‖H x - G x‖^2) ≤ B / r) (he : (∫ x, (g x)^2) ≤ r*B)
    (s : Finset (Lattice d)) (hs : ∀ l ∈ s, ‖frequency R l‖ ≤ r) :
    R ^ d * ∑ l ∈ s, ‖divCoeff R (fun x => Shell.freq (H x)) l‖ ^ 2 ≤ 4 * B * r := by
  have ht : Function.support (H - G) ⊆ cube d R := by
    intro x hx
    by_contra h
    have h₁ : H x = 0 := Function.notMem_support.mp (fun hx => h (hHs hx))
    have h₂ : G x = 0 := Function.notMem_support.mp (fun hx => h (hGs hx))
    exact hx (by simp [h₁, h₂])
  have h₂ := (BallEstimate.freq_integrability (hH.sub hG) (hH₂.sub hG₂)).2
  have he' : TorsionEnergy R (divCoeff R (fun x => Shell.freq ((H-G) x))) (B / r) :=
    energy_le hR h₂ (embed_support ht) (by simpa only [Shell.freq_norm_sq, Pi.sub_apply] using hb)
  have hk := remainder_energy hR hr he' s hs
  simp_rw [coeff_sub hH hG] at hk
  refine combine hR s hk ?_
  simp_rw [coeff_of_weak_div hG hdiv]
  exact (scalar_energy hR hg hgs s).trans he

end Fourier

section Intervals
open Lines

variable {F : Set (X d)} {U : Fin m → Set (X d)} {e : Fin m → X d}

private theorem vec_support (hp : pieces F U e) (a : Fin m → X d → ℝ) :
    Function.support (vec U e a) ⊆ F := by
  intro x hx
  by_contra h
  have hh (i) : x ∉ U i := fun hi => h (hp.2.2.symm ▸ mem_iUnion.mpr ⟨i, hi⟩)
  exact hx (by simp [vec, hh])

private theorem scal_support (hp : pieces F U e) (a : Fin m → X d → ℝ) :
    Function.support (scal U a) ⊆ F := by
  intro x hx
  by_contra h
  have hh (i) : x ∉ U i := fun hi => h (hp.2.2.symm ▸ mem_iUnion.mpr ⟨i, hi⟩)
  exact hx (by simp [scal, hh])

/-- Use the actual cutoff and slope in the interval decomposition so that
all three fields vanish off F, including at the boundary of the cube. -/
theorem growth_of_pieces (hR : 0 < R) (hf : F ⊆ cube d R) (hp : pieces F U e) :
    ChordGrowth R
      (divCoeff R (fun x => Shell.freq (vec U e (fun i => full (U i) (e i)) x)))
      (4 * chords U e) := by
  obtain ⟨hH,hH₂,-⟩ := split_field hp
  intro r hr s hs
  have hfull (i) := full_control (hp.1 i).1 (hp.1 i).2.1 (hp.1 i).2.2
  have ht (i) := cut_control (hp.1 i).1 (hp.1 i).2.1 (hp.1 i).2.2 hr
  have hg (i) := slope_control (hp.1 i).1 (hp.1 i).2.1 (hp.1 i).2.2 hr
  obtain ⟨hG,hG₂⟩ := vec_Lp hp ht
  have hg₂ := (scal_Lp hp hg).2
  refine ball_bound hR hr hH hH₂ ((vec_support hp _).trans hf)
    hG hG₂ ((vec_support hp _).trans hf) hg₂ ((scal_support hp _).trans hf)
    ?_ ?_ ?_ s hs
  · intro φ hφ
    rw [vec_integral hp ht hφ, scal_integral hp hg hφ.continuous, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ =>
      cut_pair (hp.1 i).1 (hp.1 i).2.1 (hp.1 i).2.2 hr φ hφ
  · simp_rw [vec_sub]
    rw [vec_sq hp (fun i => (hfull i).sub (ht i)), chords, Finset.sum_div]
    exact Finset.sum_le_sum fun i _ =>
      remainder_sq (hp.1 i).1 (hp.1 i).2.1 (hp.1 i).2.2 hr
  · rw [scal_sq hp hg, chords, Finset.mul_sum]
    exact le_of_eq (Finset.sum_congr rfl fun i _ =>
      slope_sq (hp.1 i).1 (hp.1 i).2.1 (hp.1 i).2.2 hr)

/-- The field on the repeated inner domain acts as zero on exterior tests.
Its Fourier bound charges four times the sum of the inner chord integrals. -/
theorem chordField_four {Z : Cell d} (hz : Z.U ⊆ Z.Q) (hR : 0 < R)
    (P : Places Z R n) (hp : pieces Z.U U e) :
    ∃ K : Lattice d → ℂ, TestField P K ∧ ChordGrowth R K (n * 4 * chords U e) := by
  have hu : P.set Z.U ⊆ cube d R :=
    iUnion_subset fun i => (image_mono hz).trans (P.inside i)
  obtain ⟨V,v,hp',hsum⟩ := repeated_pieces hz P hp
  obtain ⟨hi,h₂,-⟩ := split_field hp'
  have hmem := (BallEstimate.freq_integrability hi h₂).2
  have htest := testField hR hu hmem (embed_support (vec_support hp' _))
    (Shell.unitDivergence_of_real (Lines.unit hp'))
  have hg := growth_of_pieces hR hu hp'
  rw [hsum, ← mul_assoc, mul_comm (4 : ℝ) (n : ℝ)] at hg
  exact ⟨_, htest, hg⟩

/-- Section 6, the periodic chord field. The dimension restriction of the
paper is unnecessary for this step. -/
theorem chordField : Filler.ChordField d := by
  refine ⟨4, by norm_num, ?_⟩
  intro Z A b R n m hZ hR _ P U e hp
  exact chordField_four hZ.inner hR P hp

end Intervals

end Packing.PeriodicChord
