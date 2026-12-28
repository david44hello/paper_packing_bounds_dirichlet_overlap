-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - An L1 bound on the smoothed indicator at every width via the translation inequality.
module
public import Packing.Core
public import Packing.Exterior.Translate
public import Packing.Filler.Localization

@[expose] public noncomputable section
open MeasureTheory Set Metric Filter Topology
open scoped ContDiff ENNReal
namespace Packing.Exterior
open Stability
open Filler
variable {d : ℕ} {S : Set (X d)} {b : ℝ}

theorem shift_l1 (ho : IsOpen S) (hb : Bornology.IsBounded S) (z : X d) :
    (∫ x, |chi S (x-z) - chi S x|) ≤ 2 * (1+‖z‖) * loss S := by
  let f := fun x => chi S (x-z)
  have hi := chi_int ho hb
  have hf : Integrable f := hi.comp_sub_right z
  have hs : (∫ x, chi S x) = vol S := by
    unfold chi
    rw [integral_indicator ho.measurableSet]
    simp [vol,measureReal_def]
  have hsub : (∫ x, f x) = vol S := (integral_sub_right_eq_self (chi S) z).trans hs
  have he : (fun x => |chi S (x-z) - chi S x|) =
      (fun x => (f x + chi S x) - 2 * S.indicator f x) := by
    funext x
    by_cases h : x ∈ S <;> by_cases hz : x - z ∈ S <;> norm_num [chi, f, h, hz]
  have hsum : Integrable (fun x => f x + chi S x) := hf.add hi
  rw [he, integral_sub hsum ((hf.indicator ho.measurableSet).const_mul 2), integral_add hf hi,
    integral_const_mul, integral_indicator ho.measurableSet, hs, hsub]
  dsimp [f]
  linarith only [translate_chi ho hb z]

theorem smooth_L1 (ho : IsOpen S) (hb : Bornology.IsBounded S) (hp : 1 ≤ b) :
    Integrable (transition S (smooth S b)) ∧
      (∫ x, transition S (smooth S b) x) ≤ 4 * b * loss S := by
  have bp : 0 < b := by linarith
  let f (x z : X d) := kernel d z * (chi S (x - b • z) - chi S x)
  have hm : Measurable (chi S) := measurable_const.indicator ho.measurableSet
  have hkernel : Continuous (kernel d) := (bump d).continuous_normed
  have hmeas : Measurable (Function.uncurry f) := by
    have hc : Continuous (fun p : X d × X d => p.1 - b • p.2) := by fun_prop
    exact (hkernel.measurable.comp measurable_snd).mul
      ((hm.comp hc.measurable).sub (hm.comp measurable_fst))
  have hh : AEStronglyMeasurable (Function.uncurry f) (volume.prod volume) :=
    hmeas.aestronglyMeasurable
  have hz (z : X d) : Integrable (fun x => f x z) :=
    (((chi_int ho hb).comp_sub_right (b • z)).sub (chi_int ho hb)).const_mul _
  have hle (z : X d) : (∫ x, ‖f x z‖) ≤ kernel d z * (4 * b * loss S) := by
    simp only [f, norm_mul, Real.norm_of_nonneg (kernel_nn _), Real.norm_eq_abs,
      integral_const_mul]
    by_cases h : kernel d z = 0
    · simp [h]
    apply mul_le_mul_of_nonneg_left _ (kernel_nn z)
    apply (shift_l1 ho hb _).trans
    apply mul_le_mul_of_nonneg_right _ (loss_ge_zero _)
    rw [norm_smul, Real.norm_of_nonneg bp.le]
    nlinarith [kernel_support h]
  have hint : Integrable (fun z => ∫ x, ‖f x z‖) := by
    refine ((kernel_int d).mul_const (4 * b * loss S)).mono' hh.norm.prod_swap.integral_prod_right' ?_
    refine Eventually.of_forall fun z => ?_
    rw [Real.norm_of_nonneg (integral_nonneg fun x => norm_nonneg (f x z))]
    exact hle z
  have hi : Integrable (Function.uncurry f) (volume.prod volume) :=
    (integrable_prod_iff' hh).mpr ⟨Eventually.of_forall hz,hint⟩
  have he : transition S (smooth S b) = fun x => ‖∫ z, f x z‖ := by
    ext x
    change |smooth S b x - chi S x| = _
    simp only [f, mul_sub]
    rw [smooth_eq S bp x, integral_sub (smooth_int ho b x) ((kernel_int d).mul_const (chi S x)),
      integral_mul_const, kernel_one, one_mul, Real.norm_eq_abs]
  rw [he]
  refine ⟨hi.integral_prod_left.norm, ?_⟩
  refine (integral_mono hi.integral_prod_left.norm hi.norm.integral_prod_left
    (fun x => norm_integral_le_integral_norm (f x))).trans ?_
  change (∫ x, ∫ z, ‖f x z‖) ≤ _
  rw [integral_integral_swap (f := fun x z => ‖f x z‖) hi.norm]
  refine (integral_mono hint ((kernel_int d).mul_const (4 * b * loss S)) hle).trans_eq ?_
  rw [integral_mul_const, kernel_one, one_mul]

end Packing.Exterior
