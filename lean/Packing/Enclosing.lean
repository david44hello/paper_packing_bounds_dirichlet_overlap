-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Packing.Secant

@[expose] public noncomputable section
open MeasureTheory Bornology Filter Set Topology
open scoped Function
namespace Packing

namespace Secant
variable {d : ℕ} {U : Set (X d)} {t a : ℝ}

def cost (d : ℕ) (a : ℝ) : ℝ :=
  (Weyl 1 d * a^(1+(d:ℝ)/2))*7*(1+((d:ℝ)+2)/(12*a))

theorem deficit_bound (h : Means d) (ho : IsOpen U) (hb : IsBounded U) (hn : U.Nonempty)
    (ha : 0 < a) : 0 ≤ deficit U a ∧ deficit U a ≤ cost d a * loss U := by
  let W := Weyl 1 d * a^(1+(d:ℝ)/2)
  let T := ((d:ℝ)+2)/(12*a)
  have hw : 0 < W := by unfold W Weyl; positivity
  have ht : 0 < T := by unfold T; positivity
  obtain ⟨hl,hu⟩ := h U ho hn hb.measure_lt_top.ne a ha
  have h0 : 0 ≤ HeatDomain.loss U T := by
    refine le_csInf ⟨_,0,(HeatDomain.testFunctions U).zero_mem,rfl⟩ ?_
    rintro _ ⟨v,_,rfl⟩
    exact HeatDomain.cost_nonneg U ht v
  have hx : deficit U a = W * (vol U - HeatDomain.rieszMean 1 U a / W) := by
    rw [mul_sub,mul_div_cancel₀ _ hw.ne']
    unfold W deficit
    ring
  rw [hx]
  refine ⟨mul_nonneg hw.le (h0.trans hl),?_⟩
  exact (mul_le_mul_of_nonneg_left (hu.trans
    (mul_le_mul_of_nonneg_left (Stability.time_comparison U ht.le) (by norm_num))) hw.le).trans_eq
    (by unfold W cost; ring)

theorem count_and_mean (hd : 2 ≤ d) (h : Means d) (ho : IsOpen U) (hb : IsBounded U)
    (hn : U.Nonempty) (ht : 0 < t) (ht' : t < 1/32) :
    N U (1-t) + deficit U (1-t)/t ≤
      L d * vol U * (1-t/2) + (3 * cost d (1-t) / t) * loss U := by
  have ha : 0 < 1-t := by linarith
  have hba : 1-t ≤ 1-t/2 := by linarith
  have hb' : 1-t/2 ≤ 1 := by linarith
  have hlo := (deficit_bound h ho hb hn (ha.trans_le hba)).1
  have hhi := (deficit_bound h ho hb hn ha).2
  have hs := ramp (by omega) ho hb hn hba
  have hg := mul_le_mul_of_nonneg_left (power hd ha hba hb') (vol_pos ho hb hn).le
  unfold deficit at *
  apply le_of_mul_le_mul_right _ ht
  rw [add_mul,div_mul_cancel₀ _ ht.ne',add_mul,mul_right_comm (3 * cost d (1-t) / t), div_mul_cancel₀ _ ht.ne']
  linarith only [hlo,hhi,hs,hg]

end Secant
end Packing
