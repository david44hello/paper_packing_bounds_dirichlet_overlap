-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Repeated Fourier trials for the cube estimate in section 3.
module
public import Packing.Core
public import Packing.RepeatedTrials.Symbol
public import Packing.RepeatedTrials.Rows

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ComplexConjugate InnerProductSpace
namespace Packing.RepeatedTrials
open Classical Stability
variable {d n k r : ℕ} {R b A δ M : ℝ}

open GramFactor Stability.Fourier
variable {f : X d → ℝ}

/-- The R⁻ᵈ convention for field coefficients in §3.4. -/
def hat (R : ℝ) (f : X d → ℝ) (p : Lattice d) :=
  ((R ^ d : ℝ) : ℂ)⁻¹ * ∫ x in cube d R, (f x : ℂ) * conj (character R p x)

theorem char_shift (hR : 0 < R) (p : Lattice d) (x y : X d) :
    character R p x = character R p y * character R p (wrap R (x-y)) := by
  rw [character_wrap hR]
  unfold character
  rw [← Complex.exp_add, inner_sub_right, Complex.ofReal_sub]
  congr 1
  ring

theorem hat_smooth (κ : Cutoffs) (hR : 0 < R) (hf : Potential (cube d R) f 1)
    (p : Lattice d) : hat R (smoothField κ R f) p = axialSymbol κ R p * hat R f p := by
  let _ := finite_cell d R
  let μ := volume.restrict (cube d R)
  let F := fun (x : X d) (y : ℝ) =>
    (((κ.K y * f (wrap R (x - axial d y))) : ℝ) : ℂ) * conj (character R p x)
  have hj := wrap_joint d hR
  have hk : Integrable κ.K := κ.K.integrable
  have hi : Integrable (Function.uncurry F) (μ.prod volume) := by
    refine (hk.comp_snd μ).mono' ?_ ?_
    · have hm := (hk.comp_snd μ).aestronglyMeasurable.mul (hf.1.comp_quasiMeasurePreserving hj)
      exact (Complex.ofRealCLM.continuous.comp_aestronglyMeasurable hm).mul
        ((character_continuous R p).comp continuous_fst).star.aestronglyMeasurable
    · filter_upwards [hj.ae hf.2] with z hz
      simp only [Function.uncurry,F,norm_mul,RCLike.norm_conj,character_norm,mul_one,
        Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (κ.positive _),abs_of_nonneg hz.1]
      exact mul_le_of_le_one_right (κ.positive _) hz.2
  have he (x) : (smoothField κ R f x : ℂ) * conj (character R p x) = ∫ y, F x y := by
    unfold F smoothField
    rw [integral_mul_const,integral_complex_ofReal]
  have hy (y) : (∫ x, F x y ∂μ) =
      ((κ.K y : ℂ) * conj (character R p (axial d y))) *
        ∫ x, (f x : ℂ) * conj (character R p x) ∂μ := by
    have hm := (Complex.ofRealCLM.continuous.comp_aestronglyMeasurable hf.1).mul
      (character_continuous R p).star.aestronglyMeasurable
    unfold μ
    rw [← integral_wrap hR (axial d y) (g := fun x => (f x : ℂ) * conj (character R p x)) hm,
      ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    unfold F
    rw [char_shift hR p x (axial d y), map_mul,Complex.ofReal_mul]
    ring
  unfold hat axialSymbol
  simp_rw [he]
  rw [integral_integral_swap hi]
  change _ * (∫ y, ∫ x, F x y ∂μ) = _
  simp_rw [hy]
  rw [integral_mul_const]
  unfold μ
  ring

theorem char_difference (R : ℝ) (p q : Lattice d) (x : X d) :
    conj (character R p x) * character R q x = conj (character R (p-q) x) := by
  unfold character
  rw [wave_sub,inner_sub_left,Complex.ofReal_sub,← Complex.exp_conj,
    ← Complex.exp_conj,← Complex.exp_add]
  simp only [map_mul,map_sub,Complex.conj_I,Complex.conj_ofReal]
  congr 1
  ring

theorem int_mul (hf : Potential (cube d R) f 1) {g : X d → ℂ}
    (hg : Continuous g) :
    Integrable (fun x => (f x : ℂ) * g x) (volume.restrict (cube d R)) := by
  apply (integrable_cell hg).norm.mono'
  · exact (Complex.ofRealCLM.continuous.comp_aestronglyMeasurable hf.1).mul
      hg.aestronglyMeasurable
  filter_upwards [hf.2] with x hx
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hx.1]
  exact mul_le_of_le_one_left (norm_nonneg _) hx.2

def bandPoly (κ : Cutoffs) (R : ℝ) (I : Finset (Lattice d)) (a : Modes d) (x : X d) :=
  ∑ i ∈ I, (P κ (wave R i) : ℂ) * a i * character R i x

@[fun_prop] theorem bandPoly_cont (κ : Cutoffs) (R : ℝ) (I : Finset (Lattice d)) (a : Modes d) :
    Continuous (bandPoly κ R I a) := by unfold bandPoly; fun_prop

theorem bandPoly_eq (κ : Cutoffs) (R : ℝ) (I : Finset (Lattice d)) (a : Modes d) :
    bandPoly κ R I a = poly R (P κ) (embed I a) := by
  funext x
  rw [poly_embed]
  rfl

def raw (κ : Cutoffs) (R : ℝ) (f : X d → ℝ) (p q : Lattice d) :=
  B κ R p q * hat R f (p-q)

theorem low_integral (κ : Cutoffs) (hR : 0 < R) (hf : Potential (cube d R) f 1)
    (I : Finset (Lattice d)) (a : Modes d) :
    ((R ^ d : ℝ) : ℂ)⁻¹ * (∫ x in cube d R, (smoothField κ R f x : ℂ) *
      (conj (bandPoly κ R (low R I) a x) * bandPoly κ R I a x)) =
      ∑ p ∈ low R I, conj (a p) * action I (raw κ R f) a p := by
  have hg := (smoothing κ hR hf).1
  let u := fun (p : Lattice d) (x : X d) => (P κ (wave R p) : ℂ) * a p * character R p x
  have hu (p) : Continuous (u p) := by unfold u; fun_prop
  let g := smoothField κ R f
  have h1 (p : Lattice d) :
      ((R^d : ℝ) : ℂ)⁻¹ * (∫ x in cube d R, (g x : ℂ) *
        (conj (u p x) * bandPoly κ R I a x)) = conj (a p) * action I (raw κ R f) a p := by
    unfold bandPoly action
    simp_rw [Finset.mul_sum]
    rw [integral_finsetSum I (fun q _ => int_mul (f := g) hg
      (g := fun x => conj (u p x) * u q x) ((hu p).star.mul (hu q))), Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    let c := conj ((P κ (wave R p) : ℂ) * a p) * ((P κ (wave R q) : ℂ) * a q)
    have he (x : X d) :
        (g x : ℂ) * (conj (u p x) * u q x) = c * ((g x : ℂ) * conj (character R (p-q) x)) := by
      unfold u c
      rw [map_mul, ← char_difference]
      ring
    change _ * (∫ x in cube d R, (g x : ℂ) * (conj (u p x) * u q x)) = _
    simp_rw [he]
    rw [integral_const_mul,mul_left_comm]
    change c * hat R (smoothField κ R f) (p-q) = _
    rw [hat_smooth κ hR hf]
    unfold c raw B
    rw [map_mul, Complex.conj_ofReal]
    ring
  change _ * (∫ x in cube d R, (g x : ℂ) *
    (conj (∑ i ∈ low R I, u i x) * bandPoly κ R I a x)) = _
  simp_rw [map_sum, Finset.sum_mul, Finset.mul_sum]
  rw [integral_finsetSum (low R I) (fun p _ => int_mul (f := g) hg
    (g := fun x => conj (u p x) * bandPoly κ R I a x)
    ((hu p).star.mul (bandPoly_cont κ R I a))),
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ => h1 p

end Packing.RepeatedTrials
