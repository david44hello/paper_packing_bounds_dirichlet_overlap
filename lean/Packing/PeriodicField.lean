-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.20 - Periodic divergence coefficients and the torsion bound in section 6.
module
public import Packing.Core
public import Packing.PeriodicField.Parseval
public import Packing.Filler.Torus
public import Packing.Shell.Graph
public import Packing.Torsion
public import Packing.Rigid
import TauCeti.MeasureTheory.Function.Lp.Norm

@[expose] public noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate ContDiff
namespace Packing.PeriodicField
open Filler HeatDomain

variable {d : ℕ} {R : ℝ} {S U : Set (X d)} {z : ℂ}

variable {H : X d → Shell.Trial d}

/-- Divergence coefficients, including the boundary part of the distributional
divergence of a field extended by zero. -/
def divCoeff (R : ℝ) (H : X d → Shell.Trial d) (l : Lattice d) : ℂ :=
  Product.divCoeff (frequency R l) (fun i => average R (fun x => H x i) l)

private theorem coord_mem (hH : MemLp H 2) (i : Fin d) :
    MemLp (fun x => H x i) 2 := by
  apply hH.of_le ((EuclideanSpace.proj i).continuous.comp_aestronglyMeasurable
    hH.aestronglyMeasurable)
  exact Filter.Eventually.of_forall (fun x => PiLp.norm_apply_le _ _)

private theorem coord_support (hs : Function.support H ⊆ S) (i : Fin d) :
    Function.support (fun x => H x i) ⊆ S := by
  intro x hx
  apply hs
  intro h
  exact hx (by simp [h])

theorem energy_le (hR : 0 < R) (hH : MemLp H 2)
    (hs : Function.support H ⊆ cube d R) {M : ℝ} (hb : (∫ x, ‖H x‖ ^ 2) ≤ M) :
    TorsionEnergy R (divCoeff R H) M := by
  refine ⟨fun l => ∑ i, ‖average R (fun x => H x i) l‖ ^ 2,
    fun l => Finset.sum_nonneg (fun _ _ => sq_nonneg _), fun l => Product.divCoeff_sq _ _, ?_⟩
  intro s
  have he : (∫ x, ‖H x‖ ^ 2) = ∑ i, ∫ x, ‖H x i‖ ^ 2 := by
    simp_rw [PiLp.norm_sq_eq_of_L2 _ (H _)]
    exact integral_finsetSum _ (fun i _ => (coord_mem hH i).norm.integrable_sq)
  rw [he] at hb
  rw [Finset.sum_comm, Finset.mul_sum]
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) hb
  have hp := sum_le_hasSum s (fun _ _ => sq_nonneg _)
    (hasSum_energy hR (coord_mem hH i) (coord_support hs i))
  exact (mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ R ^ d)).trans_eq
    (mul_inv_cancel_left₀ (by positivity) _)

private def modeMap (R : ℝ) (l : Lattice d) : X d →L[ℝ] ℂ :=
  -Complex.I • (Complex.ofRealCLM.comp (innerSL ℝ (frequency R l)))

private theorem mode_eq (R : ℝ) (l : Lattice d) :
    mode R l = fun x => Complex.exp (modeMap R l x) := by
  funext x
  simp [modeMap, mode, wave]

private theorem mode_smooth (R : ℝ) (l : Lattice d) : ContDiff ℝ ∞ (mode R l) := by
  rw [mode_eq]
  fun_prop

private theorem mode_grad (R : ℝ) (l : Lattice d) (i : Fin d) (x : X d) :
    Shell.testGrad (mode R l) x i =
      mode R l x * (-Complex.I * (frequency R l i : ℂ)) := by
  have h : HasFDerivAt (mode R l) (mode R l x • modeMap R l) x := by
    rw [mode_eq]
    exact (modeMap R l).hasFDerivAt.cexp
  simp [Shell.testGrad, h.fderiv, modeMap, EuclideanSpace.inner_single_right]

private def value (u : testFunctions U) (x : X d) : ℂ := u.val x

private theorem grad_moment (R : ℝ) (l : Lattice d) (i : Fin d) (u : testFunctions U) :
    moment R (fun x => Shell.realGrad u x i) l =
      Complex.I * (frequency R l i : ℂ) * moment R (value u) l := by
  have h := Shell.scalar_ibp (subset_univ U) i u (φ := mode R l)
    ((mode_smooth R l).of_le (by simp))
  rw [setIntegral_univ, setIntegral_univ] at h
  unfold moment value
  rw [h]
  simp_rw [mode_grad]
  rw [← integral_neg, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  ring

private theorem grad_mem (u : testFunctions U) : MemLp (Shell.realGrad u) 2 := by
  simpa using Shell.grad_mem univ u

/-- Parseval and integration by parts on one real test. -/
theorem hasSum_div (hR : 0 < R) (hH : MemLp H 2) (hs : Function.support H ⊆ cube d R)
    (hu : U ⊆ cube d R) (u : testFunctions U) :
    HasSum (fun l => divCoeff R H l * conj (moment R (fun x => (u.val x : ℂ)) l))
      (-(∫ x, ⟪Shell.realGrad u x, H x⟫_ℂ)) := by
  have hgrad := (Shell.grad_support u).trans (u.property.2.2.trans hu)
  have hp (i : Fin d) := hasSum_pairing hR (coord_mem (grad_mem u) i) (coord_mem hH i)
    (coord_support hgrad i) (coord_support hs i)
  have h := (hasSum_sum (s := Finset.univ) (fun i _ => hp i)).neg
  have hi (i : Fin d) : Integrable (fun x => conj (Shell.realGrad u x i) * H x i) := by
    simpa only [Pi.mul_def, Shell.realGrad, WithLp.ofLp_toLp, Complex.conj_ofReal] using
      (coord_mem (grad_mem u) i).integrable_mul (coord_mem hH i)
  rw [← integral_finsetSum _ (fun i _ => hi i)] at h
  have he (x : X d) : ⟪Shell.realGrad u x,H x⟫_ℂ =
      ∑ i, conj (Shell.realGrad u x i) * H x i := by
    simp only [PiLp.inner_apply, RCLike.inner_apply']
  simp_rw [he]
  refine h.congr_fun (fun l => ?_)
  unfold divCoeff Product.divCoeff
  rw [← Finset.sum_neg_distrib, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [grad_moment, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_I]
  unfold value
  ring

private theorem mode_shift (R : ℝ) (p l : Lattice d) (x : X d) :
    conj (mode R l x) * mode R p x = mode R (p - l) x := by
  have h : frequency R (p - l) = frequency R p - frequency R l := by
    ext i
    simp [frequency]
    ring
  unfold mode wave
  rw [← Complex.exp_conj, ← Complex.exp_add, h, inner_sub_left,
    map_mul, Complex.conj_I, Complex.conj_ofReal]
  push_cast
  congr 1
  ring

private theorem modulate (R : ℝ) (p : Lattice d) (u : testFunctions U) :
    ∃ v w : testFunctions U, ∀ x,
      value v x + Complex.I * value w x = mode R p x * value u x := by
  let mulTest (a : X d → ℝ) (ha : ContDiff ℝ ∞ a) : testFunctions U :=
    ⟨a * u.val, ha.mul u.property.1, u.property.2.1.mul_left,
      tsupport_mul_subset_right.trans u.property.2.2⟩
  refine ⟨mulTest _ (Complex.reCLM.contDiff.comp (mode_smooth R p)),
    mulTest _ (Complex.imCLM.contDiff.comp (mode_smooth R p)), ?_⟩
  intro x
  change (((mode R p x).re * u.val x : ℝ) : ℂ) +
    Complex.I * (((mode R p x).im * u.val x : ℝ) : ℂ) = _
  push_cast
  rw [← mul_assoc, ← add_mul, mul_comm Complex.I, Complex.re_add_im]
  rfl

private theorem int_mode (R : ℝ) (l : Lattice d) (u : testFunctions U) :
    Integrable (fun x => mode R l x * value u x) := by
  exact ((mode_smooth R l).continuous.mul
    (Complex.ofRealCLM.continuous.comp u.property.1.continuous)).integrable_of_hasCompactSupport
      ((u.property.2.1.comp_left Complex.ofReal_zero).mul_left)

private theorem shift_moment (R : ℝ) (p l : Lattice d) {u v w : testFunctions U}
    (hm : ∀ x, value v x + Complex.I * value w x = mode R p x * value u x) :
    conj (moment R (value v) l) + Complex.I * conj (moment R (value w) l) =
      moment R (value u) (p - l) := by
  have hi (a : testFunctions U) :
      Integrable (fun x => conj (mode R l x * value a x)) :=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp (int_mode R l a)
  unfold moment
  rw [← integral_conj, ← integral_conj, ← integral_const_mul,
    ← integral_add (hi v) ((hi w).const_mul _)]
  apply integral_congr_ae
  filter_upwards with x
  have he (a : testFunctions U) : conj (value a x) = value a x := Complex.conj_ofReal _
  rw [map_mul, map_mul, he, he, ← mode_shift, mul_assoc, ← hm]
  ring

private theorem moment_zero (R : ℝ) (u : testFunctions U) :
    moment R (value u) 0 = (Shell.mean u : ℂ) := by
  have hz : frequency R (0 : Lattice d) = 0 := by ext i; simp [frequency]
  simp [moment, mode, wave, hz, value, integral_complex_ofReal, Shell.mean]

/-- Testing against the product of a real test and the negative exponential
gives a convolution indexed by the input frequency. -/
private theorem real_convolution (hR : 0 < R) (hH : MemLp H 2)
    (hs : Function.support H ⊆ cube d R) (hu : U ⊆ cube d R)
    (hdiv : ∀ u : testFunctions U,
      -(∫ x, ⟪Shell.realGrad u x,H x⟫_ℂ) = z * (Shell.mean u : ℂ))
    (u : testFunctions U) (p : Lattice d) :
    HasSum (fun q => divCoeff R H (p - q) * moment R (value u) q)
      (z * moment R (value u) p) := by
  obtain ⟨v, w, hm⟩ := modulate R p u
  have h := (hasSum_div hR hH hs hu v).add ((hasSum_div hR hH hs hu w).mul_left Complex.I)
  have he : (Shell.mean v : ℂ) + Complex.I * (Shell.mean w : ℂ) = moment R (value u) p := by
    simpa only [moment_zero, Complex.conj_ofReal, sub_zero] using shift_moment R p 0 hm
  rw [hdiv v, hdiv w, mul_left_comm Complex.I, ← mul_add, he] at h
  apply (Equiv.subLeft p).hasSum_iff.mp
  refine h.congr_fun (fun l => ?_)
  simp only [Function.comp_apply, Equiv.subLeft_apply, sub_sub_cancel]
  rw [← shift_moment R p l hm]
  unfold value
  ring

private theorem coeff_eq (R : ℝ) (hu : U ⊆ cube d R) (a b : testFunctions U) (p : Lattice d) :
    coeff R a.val b.val p =
      (moment R (value a) p + Complex.I * moment R (value b) p) / Real.sqrt (R ^ d) := by
  unfold coeff moment
  rw [← integral_const_mul, ← integral_add (int_mode R p a) ((int_mode R p b).const_mul _),
    setIntegral_eq_integral_of_forall_compl_eq_zero]
  · congr 1
    apply integral_congr_ae
    filter_upwards with x
    unfold value mode
    ring
  intro x hx
  have hz (u : testFunctions U) : u.val x = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => hx (hu (u.property.2.2 h))
  simp [hz]

theorem acts (hR : 0 < R) (hH : MemLp H 2) (hs : Function.support H ⊆ cube d R)
    (hu : U ⊆ cube d R) (hdiv : ∀ u : testFunctions U,
      -(∫ x, ⟪Shell.realGrad u x,H x⟫_ℂ) = z * (Shell.mean u : ℂ)) :
    Acts R U (divCoeff R H) z := by
  intro a ha b hb p
  let u : testFunctions U := ⟨a, ha⟩
  let v : testFunctions U := ⟨b, hb⟩
  have h := ((real_convolution hR hH hs hu hdiv u p).add
    ((real_convolution hR hH hs hu hdiv v p).mul_left Complex.I)).div_const
    (Real.sqrt (R ^ d) : ℂ)
  have hc (q) := coeff_eq R hu u v q
  change HasSum (fun q => divCoeff R H (p - q) * coeff R u.val v.val q)
    (z * coeff R u.val v.val p)
  rw [hc p, ← mul_div_assoc, mul_add, mul_left_comm z Complex.I]
  refine h.congr_fun (fun q => ?_)
  rw [hc q]
  ring

variable {Z : Cell d} {n : ℕ} {P : Places Z R n}

/-- The Fourier representation for a general field. Only the weak identity
on the union is required, even when the boundaries of the copies meet. -/
theorem testField (hR : 0 < R) (hu : P.set Z.U ⊆ cube d R)
    (hH : MemLp H 2) (hs : Function.support H ⊆ P.set Z.U)
    (hdiv : ∀ u : testFunctions (P.set Z.U),
      (∫ x, ⟪Shell.realGrad u x,H x⟫_ℂ) = -(Shell.mean u : ℂ)) :
    TestField P (divCoeff R H) := by
  refine ⟨acts hR hH (hs.trans hu) hu (fun u => by rw [hdiv, neg_neg, one_mul]), ?_⟩
  intro O _ ho hdis
  apply acts hR hH (hs.trans hu) ho
  intro u
  have hz (x : X d) : ⟪Shell.realGrad u x,H x⟫_ℂ = 0 := by
    by_cases hx : H x = 0
    · simp [hx]
    have hg : Shell.realGrad u x = 0 := Function.notMem_support.mp
      (fun h => Set.disjoint_left.mp hdis (hs hx) (u.property.2.2 (Shell.grad_support u h)))
    simp [hg]
  simp [hz]

theorem divCoeff_congr {G : X d → Shell.Trial d} (h : H =ᵐ[volume] G) :
    divCoeff R H = divCoeff R G := by
  funext l
  apply congrArg (Product.divCoeff (frequency R l))
  funext i
  unfold average moment
  congr 1
  apply integral_congr_ae
  filter_upwards [h] with x hx
  rw [hx]

theorem testField_ae (hR : 0 < R) (ho : MeasurableSet (P.set Z.U))
    (hu : P.set Z.U ⊆ cube d R) (hH : MemLp H 2)
    (hs : ∀ᵐ x ∂volume, x ∉ P.set Z.U → H x = 0)
    (hdiv : ∀ u : testFunctions (P.set Z.U),
      (∫ x, ⟪Shell.realGrad u x,H x⟫_ℂ) = -(Shell.mean u : ℂ)) :
    TestField P (divCoeff R H) := by
  have hh : H =ᵐ[volume] (P.set Z.U).indicator H := by
    filter_upwards [hs] with x hx
    by_cases h : x ∈ P.set Z.U
    · exact (indicator_of_mem h H).symm
    rw [indicator_of_notMem h, hx h]
  rw [divCoeff_congr hh]
  refine testField hR hu (hH.indicator ho.nullMeasurableSet) support_indicator_subset ?_
  intro u
  refine Eq.trans ?_ (hdiv u)
  apply integral_congr_ae
  filter_upwards [hh] with x hx
  rw [← hx]

/-- A field in the L² space of the union can be extended by zero.
Its integral and energy are those on that space. -/
theorem of_fields (hR : 0 < R) (ho : IsOpen (P.set Z.U)) (hu : P.set Z.U ⊆ cube d R)
    (H : Shell.Fields (P.set Z.U)) {M : ℝ} (hb : ‖H‖ ^ 2 ≤ M)
    (hdiv : ∀ u : testFunctions (P.set Z.U),
      ⟪Shell.gradMap (P.set Z.U) (P.set Z.U) u, H⟫_ℂ = -(Shell.mean u : ℂ)) :
    let K := divCoeff R ((P.set Z.U).indicator (⇑H))
    TestField P K ∧ TorsionEnergy R K M := by
  have h₂ : MemLp ((P.set Z.U).indicator (⇑H)) 2 :=
    (memLp_indicator_iff_restrict ho.measurableSet.nullMeasurableSet).mpr (Lp.memLp H)
  have hs : Function.support ((P.set Z.U).indicator (⇑H)) ⊆ P.set Z.U :=
    support_indicator_subset
  refine ⟨testField hR hu h₂ hs ?_, energy_le hR h₂ (hs.trans hu) ?_⟩
  · intro u
    refine Eq.trans ?_ (hdiv u)
    rw [L2.inner_def, ← integral_indicator ho.measurableSet]
    have hg : (⇑(Shell.gradMap (P.set Z.U) (P.set Z.U) u)) =ᵐ[volume.restrict (P.set Z.U)]
        Shell.realGrad u := (Shell.grad_mem (P.set Z.U) u).coeFn_toLp
    apply integral_congr_ae
    filter_upwards [(ae_restrict_iff' ho.measurableSet).mp hg] with x hx
    by_cases hm : x ∈ P.set Z.U
    · simp only [indicator_of_mem hm, hx hm]
    simp [indicator_of_notMem hm]
  rwa [integral_norm_sq_eq_toReal_eLpNorm_sq h₂.aestronglyMeasurable,
    eLpNorm_indicator_eq_eLpNorm_restrict ho.measurableSet.nullMeasurableSet, ← Lp.norm_def]

/-- Section 6, the periodic torsion field on all copies of U. -/
theorem torsionField (hd : 2 ≤ d) : Filler.TorsionField d := by
  intro Z A b R n hZ hR _ P
  have hi (i : Fin n) : P.move i '' Z.U ⊆ cube d R :=
    (image_mono hZ.inner).trans (P.inside i)
  have ho (i : Fin n) : IsOpen (P.move i '' Z.U) :=
    (P.move i).toHomeomorph.isOpenMap _ hZ.op
  have hb (i : Fin n) : Bornology.IsBounded (P.move i '' Z.U) :=
    (cube_bounded d R).subset (hi i)
  have hu : P.set Z.U ⊆ cube d R := iUnion_subset hi
  have hsum : torsion (P.set Z.U) ≤ n * torsion Z.U := by
    refine (torsion_union_le (by omega) ho hb (fun i j hij =>
      (P.disjoint hij).mono (image_mono hZ.inner) (image_mono hZ.inner))).trans_eq ?_
    simp [Motion.torsion d _ Z.U hZ.op (hZ.bounded.subset hZ.inner)]
  obtain ⟨H, hE, hdiv⟩ := Shell.project_field hd ((cube_bounded d R).subset hu)
    (Subset.rfl : P.set Z.U ⊆ P.set Z.U)
  exact ⟨_, of_fields hR (isOpen_iUnion ho) hu H (hE.trans hsum) hdiv⟩

end Packing.PeriodicField
