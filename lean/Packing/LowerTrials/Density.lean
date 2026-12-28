-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Identify the repeated potential measure with squared multiplication in physical space.
module
public import Packing.Core
public import Packing.Filler.Torus
import TauCeti.MeasureTheory.Function.Lp.Norm

@[expose] public noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace Packing.LowerTrials
open Filler
variable {d n K J a : ℕ} {R t γ b A C : ℝ} {Z : Cell d}

/-- A nonnegative bounded version of the repeated potential, zero off
the original components. -/
structure Density (d : ℕ) (A : ℝ) where
  val : X d → ℝ
  meas : Measurable val
  nonneg : ∀ x, 0 ≤ val x
  bound : ∀ x, val x ≤ A
  int : Integrable val

namespace Density

variable (W : Density d A)
def ν : Measure (X d) := volume.withDensity (fun x => ENNReal.ofReal (W.val x))

instance finite : IsFiniteMeasure W.ν where
  measure_univ_lt_top := by
    unfold ν
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact lt_top_iff_ne_top.mpr ((lintegral_ofReal_ne_top_iff_integrable
      W.meas.aestronglyMeasurable (Filter.Eventually.of_forall W.nonneg)).mpr W.int)

theorem total : W.ν.real univ = ∫ x, W.val x := by
  unfold Measure.real ν
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact (integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall W.nonneg) W.meas.aestronglyMeasurable).symm

theorem ae {p : X d → Prop} :
    (∀ᵐ x ∂W.ν, p x) ↔ ∀ᵐ x ∂volume, W.val x ≠ 0 → p x := by
  rw [ν, ae_withDensity_iff W.meas.ennreal_ofReal]
  exact Filter.eventually_congr (Filter.Eventually.of_forall fun x => by
    rw [Ne, ENNReal.ofReal_eq_zero, show W.val x ≤ 0 ↔ W.val x = 0 from
      ⟨fun h => le_antisymm h (W.nonneg x), fun h => h.le⟩])

def apply (f : X d → ℂ) := fun x => (Real.sqrt (W.val x) : ℂ) * f x

theorem sq (f : X d → ℂ) (x : X d) :
    ‖W.apply f x‖ ^ 2 = W.val x * ‖f x‖ ^ 2 := by
  rw [apply, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (W.nonneg _)]

theorem mem {f : X d → ℂ} (hf : MemLp f 2) : MemLp (W.apply f) 2 := by
  refine (memLp_two_iff_integrable_sq_norm
    ((W.meas.sqrt.complex_ofReal.aestronglyMeasurable).mul hf.aestronglyMeasurable)).mpr ?_
  change Integrable (fun x => ‖W.apply f x‖ ^ 2)
  simp_rw [W.sq]
  apply (hf.norm.integrable_sq.const_mul A).mono'
  · exact W.meas.aestronglyMeasurable.mul (hf.aestronglyMeasurable.norm.pow 2)
  filter_upwards with x
  rw [Real.norm_of_nonneg (mul_nonneg (W.nonneg _) (sq_nonneg _))]
  exact mul_le_mul_of_nonneg_right (W.bound _) (sq_nonneg _)

theorem mem_weighted {f : X d → ℂ} (hm : Measurable f) (hf : MemLp f 2 W.ν) :
    MemLp (W.apply f) 2 := by
  refine (memLp_two_iff_integrable_sq_norm
    (W.meas.sqrt.complex_ofReal.mul hm).aestronglyMeasurable).mpr ?_
  have h : Integrable (fun x => ‖f x‖ ^ 2) W.ν := hf.norm.integrable_sq
  rw [ν, integrable_withDensity_iff_integrable_smul' W.meas.ennreal_ofReal
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))] at h
  change Integrable (fun x => ‖W.apply f x‖ ^ 2)
  simp_rw [W.sq]
  simpa only [smul_eq_mul, ENNReal.toReal_ofReal (W.nonneg _)] using h

theorem energy (f : X d → ℂ) :
    (∫ x, ‖W.apply f x‖ ^ 2) = ∫ x, ‖f x‖ ^ 2 ∂W.ν := by
  rw [ν, integral_withDensity_eq_integral_toReal_smul W.meas.ennreal_ofReal
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  simp only [W.sq, ENNReal.toReal_ofReal (W.nonneg _), smul_eq_mul]

theorem bound_energy {f : X d → ℂ} (hf : MemLp f 2) :
    (∫ x, ‖W.apply f x‖ ^ 2) ≤ A * ∫ x, ‖f x‖ ^ 2 := by
  rw [← integral_const_mul]
  refine integral_mono (W.mem hf).norm.integrable_sq (hf.norm.integrable_sq.const_mul _) ?_
  intro x
  exact (W.sq _ _).trans_le (mul_le_mul_of_nonneg_right (W.bound _) (sq_nonneg _))

end Density

theorem norm_toLp {f : X d → ℂ} (hf : MemLp f 2) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
  rw [integral_norm_sq_eq_toReal_eLpNorm_sq hf.aestronglyMeasurable,
    Lp.norm_toLp]

end Packing.LowerTrials
