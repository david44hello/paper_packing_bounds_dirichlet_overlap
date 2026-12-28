-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Section 3. Finite Parseval identity on the cell of side R.
module
public import Packing.Core
public import Packing.GramFactor.Cell
public import Packing.Stability.Gram

@[expose] public noncomputable section
open MeasureTheory Set Filter
namespace Packing.GramFactor
open Classical Stability Stability.Fourier
variable {d : ℕ} {R M : ℝ} {U : X d → ℝ}

def character (R : ℝ) (i : Lattice d) (x : X d) : ℂ :=
  Complex.exp (Complex.I * (inner ℝ (wave R i) x : ℝ))

@[fun_prop]
theorem character_continuous (R : ℝ) (i : Lattice d) : Continuous (character R i) := by
  unfold character
  fun_prop

@[simp] theorem character_norm (R : ℝ) (i : Lattice d) (x : X d) :
    ‖character R i x‖ = 1 := by simp [character,Complex.norm_exp]

theorem character_wrap (hr : 0 < R) (i : Lattice d) (x : X d) :
    character R i (wrap R x) = character R i x := by
  simp only [character,PiLp.inner_apply,Real.inner_apply,Complex.ofReal_sum,
    Finset.mul_sum,Complex.exp_sum]
  refine Finset.prod_congr rfl fun j _ => ?_
  have he : wave R i j * wrap R x j =
      wave R i j * x j - (↑(i j * ⌊x j / R⌋) : ℝ) * (2 * Real.pi) := by
    change 2 * Real.pi / R * (i j : ℝ) * (R * Int.fract (x j / R)) =
      2 * Real.pi / R * (i j : ℝ) * x j - _
    rw [Int.fract,Int.cast_mul]
    field_simp
  simp only [he,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_intCast,
    Complex.ofReal_ofNat,mul_sub]
  have hm : Complex.I * ((↑(i j * ⌊x j / R⌋) : ℂ) * (2 * Real.pi)) =
      (↑(i j * ⌊x j / R⌋) : ℂ) * (2 * Real.pi * Complex.I) := by ring
  rw [hm,Complex.exp_sub,Complex.exp_int_mul_two_pi_mul_I,div_one]

/-- Translate a nonzero frequency by a vector giving a phase of π. -/
theorem integral_character (hr : 0 < R) {i : Lattice d} (hi : i ≠ 0) :
    (∫ x in cube d R, character R i x) = 0 := by
  have hv : wave R i ≠ 0 := by
    intro h
    apply hi
    ext j
    have hj := congrArg (fun x : X d => x j) h
    change 2 * Real.pi / R * (i j : ℝ) = 0 at hj
    have hz := (mul_eq_zero.mp hj).resolve_left (by positivity)
    exact_mod_cast hz
  let b := (Real.pi / ‖wave R i‖^2) • wave R i
  have hb : inner ℝ (wave R i) b = Real.pi := by
    unfold b
    rw [real_inner_smul_right,real_inner_self_eq_norm_sq,
      div_mul_cancel₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr hv))]
  have he (x : X d) : character R i (wrap R (x - b)) = -character R i x := by
    rw [character_wrap hr]
    unfold character
    rw [inner_sub_right,hb,Complex.ofReal_sub,mul_sub,mul_comm Complex.I (Real.pi : ℂ),
      Complex.exp_sub_pi_mul_I]
  have h := integral_wrap hr b (character_continuous R i).aestronglyMeasurable
  simp_rw [he] at h
  rw [integral_neg] at h
  exact neg_eq_self.mp h

theorem character_inner (hr : 0 < R) (i j : Lattice d) :
    (∫ x in cube d R, inner ℂ (character R i x) (character R j x)) =
      if i = j then ((R^d : ℝ) : ℂ) else 0 := by
  split
  next h =>
    subst j
    have hvol : volume.real (cube d R) = R^d := cube_vol d hr
    simp [inner_self_eq_norm_sq_to_K,hvol]
  next h =>
    have hw : wave R (j-i) = wave R j - wave R i := by
      ext k
      simp [wave,mul_sub]
    have he (x : X d) :
        inner ℂ (character R i x) (character R j x) = character R (j-i) x := by
      rw [RCLike.inner_apply]
      simp only [character,hw,inner_sub_left,Complex.ofReal_sub,← Complex.exp_conj,
        map_mul,Complex.conj_I,Complex.conj_ofReal,← Complex.exp_add]
      congr 1
      ring
    simp_rw [he]
    exact integral_character hr (sub_ne_zero.mpr (Ne.symm h))

theorem integrable_cell {E : Type*} [NormedAddCommGroup E] {g : X d → E}
    (hg : Continuous g) : Integrable g (volume.restrict (cube d R)) :=
  (hg.continuousOn.integrableOn_compact (cube_bounded d R).isCompact_closure).mono_set
    subset_closure

theorem poly_embed (T : Finset (Lattice d)) (R : ℝ) (p : X d → ℝ)
    (x : Lattice d → ℂ) (y : X d) :
    poly R p (embed T x) y =
      ∑ i ∈ T, ((p (wave R i) : ℂ) * x i) • character R i y := by
  unfold poly
  refine (Finset.sum_subset (support_le x) ?_).trans (Finset.sum_congr rfl fun i hi => ?_)
  · intro i _ hi
    simp [Finsupp.notMem_support_iff.mp hi]
  · rw [embed_at x hi]
    rfl

theorem integral_energy (T : Finset (Lattice d)) (hr : 0 < R) (a : Lattice d → ℂ) :
    (∫ y in cube d R, ‖∑ i ∈ T, a i • character R i y‖^2) =
      (∑ i ∈ T, ‖a i‖^2) * R^d := by
  let q := fun i y => a i • character R i y
  have hq (i : Lattice d) : Continuous (q i) := by unfold q; fun_prop
  have hn (z : ℂ) : (↑(‖z‖^2) : ℂ) = inner ℂ z z := by
    rw [Complex.ofReal_pow,inner_self_eq_norm_sq_to_K]; rfl
  apply Complex.ofReal_inj.mp
  rw [← integral_complex_ofReal,Complex.ofReal_mul,Complex.ofReal_sum,Finset.sum_mul]
  change (∫ y in cube d R, (↑(‖∑ i ∈ T, q i y‖^2) : ℂ)) = _
  simp_rw [hn,sum_inner,inner_sum]
  rw [integral_finsetSum _ (fun i _ => integrable_cell (by fun_prop))]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [integral_finsetSum _ (fun j _ => integrable_cell (by fun_prop))]
  simp only [q,inner_smul_left,inner_smul_right,integral_const_mul,character_inner hr]
  rw [Finset.sum_eq_single_of_mem i hi]
  · simp only [ite_true,RCLike.inner_apply',mul_assoc]
    ring
  · intro j _ hj
    simp [Ne.symm hj]

/-- Parseval on the exact finite support used by the compression. -/
theorem parseval (T : Finset (Lattice d)) (hr : 0 < R) (p : X d → ℝ) (x : Lattice d → ℂ) :
    average R (fun y => ‖poly R p (embed T x) y‖^2) =
      ∑ i ∈ T, ‖(p (wave R i) : ℂ) * x i‖^2 := by
  unfold Stability.average
  simp_rw [poly_embed]
  rw [integral_energy T hr (fun i => (p (wave R i) : ℂ) * x i),
    mul_div_cancel_right₀ _ (pow_ne_zero _ hr.ne')]

/-- Bound either weighted form before assembling the two signs. -/
theorem weighted_bound (T : Finset (Lattice d)) (hr : 0 < R) (hM : 0 ≤ M)
    (hU : Potential (cube d R) U M) (p : X d → ℝ) (hp : ∀ v, p v ∈ Icc (0 : ℝ) 1)
    (x : Lattice d → ℂ) :
    average R (fun y => U y * ‖poly R p (embed T x) y‖^2) ≤ M * ∑ i ∈ T, ‖x i‖^2 := by
  have hc : Continuous (fun y => ‖poly R p (embed T x) y‖^2) := by
    simp_rw [poly_embed]
    fun_prop
  calc
    _ ≤ average R (fun y => M * ‖poly R p (embed T x) y‖^2) := by
      apply div_le_div_of_nonneg_right _ (pow_nonneg hr.le _)
      refine integral_mono_of_nonneg ?_ (integrable_cell (continuous_const.mul hc)) ?_
      · exact hU.2.mono fun _ hy => mul_nonneg hy.1 (sq_nonneg _)
      · exact hU.2.mono fun _ hy => mul_le_mul_of_nonneg_right hy.2 (sq_nonneg _)
    _ = M * (∑ i ∈ T, ‖(p (wave R i) : ℂ) * x i‖^2) := by
      rw [← parseval T hr p x,Stability.average,Stability.average,integral_const_mul,mul_div_assoc]
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) hM
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hp _).1]
      exact pow_le_pow_left₀ (mul_nonneg (hp _).1 (norm_nonneg _))
        (mul_le_of_le_one_left (norm_nonneg _) (hp _).2) _

end Packing.GramFactor
