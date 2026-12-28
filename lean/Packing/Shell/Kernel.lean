-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - The Fourier shell estimates for nested domains in Section 2.
module
public import Packing.Shell.Spectral

@[expose] public noncomputable section
open MeasureTheory Set Module
open scoped InnerProductSpace
namespace Packing.Shell
variable {d : ℕ} {t : ℝ}

open scoped ComplexConjugate

theorem band_norm (ht' : t < 1/32) {p : X d} (hp : p ∈ band d t) : ‖p‖ ≤ 2 := by
  nlinarith [hp.2]

theorem band_compact (ht' : t < 1/32) : IsCompact (band d t) :=
  (isCompact_closedBall (0 : X d) 2).of_isClosed_subset band_closed
    (fun _ hp => by simpa [Metric.mem_closedBall] using band_norm ht' hp)

def J (t : ℝ) (ξ : X d) := ∫ p in band d t, (weight t (p-ξ))⁻¹

theorem inv_continuous (ht : 0 < t) : Continuous (fun q : X d => (weight t q)⁻¹) :=
  (show Continuous (@weight d t) by unfold weight; fun_prop).inv₀
    (fun q => (weight_pos ht q).ne')

theorem J_nonneg (ht : 0 < t) (ξ : X d) : 0 ≤ J t ξ :=
  integral_nonneg (fun p => (inv_pos.mpr (weight_pos ht (p-ξ))).le)

theorem inv_integrable (ht : 0 < t) (ht' : t < 1/32) (ξ : X d) :
    IntegrableOn (fun p => (weight t (p-ξ))⁻¹) (band d t) :=
  ((inv_continuous ht).comp (continuous_id.sub continuous_const)).continuousOn.integrableOn_compact
    (band_compact ht')

theorem J_measurable (ht : 0 < t) : Measurable (@J d t) := by
  have h : Continuous (fun z : X d × X d => (weight t (z.2-z.1))⁻¹) :=
    (inv_continuous ht).comp (continuous_snd.sub continuous_fst)
  exact (h.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (band d t))).measurable

variable {F S : Set (X d)} {K : X d → ℂ}

/-- Distributional divergence identity after Fourier transformation and
change of variable. The normalization factor is included in K. -/
def Reproduces (D : Spectral F S t) (K : X d → ℂ) : Prop :=
  ∀ (v : Trial D.n) (p : X d), Integrable (fun ξ => K ξ * D.T v (p-ξ)) ∧
    D.T v p = ∫ ξ, K ξ * D.T v (p-ξ)

private theorem dual_sum {D : Spectral F S t} {k : ℕ} (v : Fin k → Trial D.n)
    (hv : Orthonormal ℂ v) (p : X d) :
    ∃ w ∈ Submodule.span ℂ (range v), ‖D.T w p‖ = ∑ i, power (D.T (v i)) p ∧
      ‖w‖^2 = ∑ i, power (D.T (v i)) p := by
  let c := fun i => conj (D.T (v i) p)
  let w := ∑ i, c i • v i
  have h : D.T w p = ((∑ i, power (D.T (v i)) p : ℝ) : ℂ) := by
    simp [w, c, power, Finset.sum_apply, Complex.conj_mul']
  refine ⟨w, Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ <|
    Submodule.subset_span (mem_range_self i)), ?_, ?_⟩
  · rw [h, Complex.norm_real, Real.norm_of_nonneg (show 0 ≤ ∑ i, power (D.T (v i)) p from
      Finset.sum_nonneg fun i _ => sq_nonneg _)]
  · rw [@InnerProductSpace.norm_sq_eq_re_inner ℂ (Trial D.n), hv.inner_sum]
    simp [c, power, Complex.mul_conj, Complex.normSq_eq_norm_sq, -Complex.ofReal_pow]

private theorem young (w a b : ℝ) (hw : 0 < w) :
    10 * (a*b) ≤ 25 * (a^2 * w⁻¹) + w * b^2 := by
  field_simp
  nlinarith [sq_nonneg (5*a-w*b)]

/-- One row of the Hilbert–Schmidt bound. Evaluate the kernel on the vector
dual to this row to avoid choosing a second weighted orthonormal basis. -/
theorem row_estimate (ht : 0 < t) {D : Spectral F S t} (hk : Reproduces D K)
    {k : ℕ} (v : Fin k → Trial D.n) (hv : Orthonormal ℂ v)
    (hw : ∀ w ∈ Submodule.span ℂ (range v),
      (∫ q, weight t q * power (D.T w) q) ≤ 5 * ‖w‖^2)
    (p : X d) (hi : Integrable (fun ξ => power K ξ * (weight t (p-ξ))⁻¹)) :
    ∑ i, power (D.T (v i)) p ≤ 5 * ∫ ξ, power K ξ * (weight t (p-ξ))⁻¹ := by
  obtain ⟨w, hmem, hval, hnorm⟩ := dual_sum (D := D) v hv p
  obtain ⟨hiw, heq⟩ := hk w p
  have hshift := (integrable_comp_sub_left
    (fun q => weight t q * power (D.T w) q) p).mpr (weighted_integrable D w)
  have h := integral_mono (hiw.norm.const_mul 10) ((hi.const_mul 25).add hshift)
    (fun ξ => by
      simp only [Pi.add_apply, norm_mul, power]
      exact young _ _ _ (weight_pos ht _))
  rw [integral_add' (hi.const_mul _) hshift, integral_const_mul, integral_const_mul,
    integral_sub_left_eq_self (fun q => weight t q * power (D.T w) q) volume p] at h
  have hn := norm_integral_le_integral_norm (μ := volume) (fun ξ => K ξ * D.T w (p-ξ))
  rw [← heq, hval] at hn
  linarith [hw w hmem]


/-- Fubini, the shell restriction and the bound on input weights give the
common last dimension estimate in (2.7) and (4.4). -/
theorem kernel_bound (ht : 0 < t) (ht' : t < 1/32) (hI : RampIntegral d)
    {D : Spectral F S t} (hk : Reproduces D K) (hm : Measurable K)
    (hi : Integrable (fun ξ => power K ξ * J t ξ)) :
    N F 1 ≤ N S (1-t) + deficit S (1-t) / t + 10 * ∫ ξ, power K ξ * J t ξ := by
  let g := fun z : X d × X d => power K z.2 * (weight t (z.1-z.2))⁻¹
  have hg : Integrable g ((volume.restrict (band d t)).prod volume) := by
    have hgm : Measurable g := ((hm.comp measurable_snd).norm.pow_const 2).mul
      ((inv_continuous ht).comp (continuous_fst.sub continuous_snd)).measurable
    refine (integrable_prod_iff' hgm.aestronglyMeasurable).mpr
      ⟨Filter.Eventually.of_forall (fun ξ => (inv_integrable ht ht' ξ).const_mul (power K ξ)), ?_⟩
    have hpos (p ξ : X d) : ‖g (p,ξ)‖ = g (p,ξ) := Real.norm_of_nonneg
      (mul_nonneg (sq_nonneg _) (inv_pos.mpr (weight_pos ht _)).le)
    simp only [hpos]
    simpa only [g, integral_const_mul, J] using hi
  obtain ⟨W,hr,hW⟩ := D.select ht ht' hI
  let e := stdOrthonormalBasis ℂ W
  let v := W.subtypeₗᵢ ∘ e
  have hv : Orthonormal ℂ v := W.subtypeₗᵢ.orthonormal_comp_iff.mpr e.orthonormal
  have hsub : Submodule.span ℂ (range v) ≤ W := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact (e i).property
  have hmass (i) : IntegrableOn (power (D.T (v i))) (band d t) := (D.mass _).integrableOn
  have h := integral_mono_ae (integrable_finsetSum _ (fun i _ => hmass i))
    (hg.integral_prod_left.const_mul 5) (hg.prod_right_ae.mono fun p hp =>
      row_estimate ht hk v hv (fun w hw => (hW w (hsub hw)).2) p hp)
  rw [integral_finsetSum _ (fun i _ => hmass i), integral_const_mul,
    ← integral_prod g hg, integral_prod_symm g hg] at h
  have hc : (finrank ℂ W : ℝ) / 2 ≤ ∑ i, (∫ p in band d t, power (D.T (v i)) p) := by
    have hlow := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (hW (v i) (e i).property).1)
    simpa [hv.norm_eq_one, div_eq_mul_inv] using hlow
  simp only [g, integral_const_mul] at h
  unfold J
  linarith

end Packing.Shell
