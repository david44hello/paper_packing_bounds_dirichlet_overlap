-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Packing.Core

@[expose] public noncomputable section
open MeasureTheory Filter Topology
namespace Packing

theorem linear_parts {a b : ℝ} (hab : a < b) (f : ℝ → ℝ) (hf : ContDiff ℝ 1 f)
    (hb : f b = 0) :
    (∫ x in Set.Ioo a b, (x-a)*deriv f x) = -(∫ x in Set.Ioo a b, f x) := by
  have hderiv (x : ℝ) : HasDerivAt f (deriv f x) x :=
    (hf.differentiable (by norm_num) x).hasDerivAt
  have hprod (x : ℝ) :
      HasDerivAt (fun y => (y - a) * f y)
        (f x + (x - a) * deriv f x) x := by
    convert! (((hasDerivAt_id x).sub_const a).mul (hderiv x)) using 1
    simp
  have hc : Continuous (fun x => (x - a) * deriv f x) :=
    (continuous_id.sub continuous_const).mul
      (hf.continuous_deriv (by norm_num))
  have hfi : IntervalIntegrable f volume a b :=
    hf.continuous.intervalIntegrable a b
  have hgi : IntervalIntegrable (fun x => (x - a) * deriv f x) volume a b :=
    hc.intervalIntegrable a b
  have hz :
      (∫ x in a..b, f x) + (∫ x in a..b, (x - a) * deriv f x) = 0 := by
    rw [← intervalIntegral.integral_add hfi hgi]
    calc
      (∫ x in a..b, f x + (x - a) * deriv f x) =
          (b - a) * f b - (a - a) * f a :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun x _ => hprod x)
          ((hf.continuous.add hc).intervalIntegrable a b)
      _ = 0 := by rw [hb]; ring
  have hconvert (g : ℝ → ℝ) :
      (∫ x in Set.Ioo a b, g x) = ∫ x in a..b, g x := by
    rw [intervalIntegral.integral_of_le hab.le]
    exact integral_Ioc_eq_integral_Ioo.symm
  rw [hconvert (fun x => (x - a) * deriv f x), hconvert f]
  linarith

end Packing
