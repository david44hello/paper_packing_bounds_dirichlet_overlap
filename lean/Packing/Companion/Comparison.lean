-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Drum.Defs.Claims
public import Packing.Secant
public import Packing.Stability.Counts
public import Packing.Product.Modes
public import Packing.ProductLimit.Comparison

@[expose] public noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace Packing.Companion

theorem lower (bound : Drum.StrictCountBound) : Stability.H81 := bound

theorem means (bound : Drum.HeatComparison) : ProductLimit.Means32 := by
  intro d hd U ho hv hf k s hk hs
  have h := (bound hd ⟨ho,hv,hf⟩ hk hs).1
  rw [Drum.freq,Drum.riesz,ite_eq_right (show s ≠ 0 by linarith)] at h
  exact h

theorem bounds (bound : Drum.HeatComparison) {d : ℕ} (hd : 1 ≤ d)
    {U : Set (X d)} (ho : IsOpen U) (hne : U.Nonempty) (hf : volume U ≠ ⊤)
    {E s : ℝ} (he : 0 < E) (hs : 1 ≤ s) :
    let t := ((d:ℝ)+2*s)/(12*E)
    let r := vol U - HeatDomain.rieszMean s U E / (Weyl s d * E^(s+(d:ℝ)/2))
    HeatDomain.loss U t ≤ r ∧ r ≤ 7 * HeatDomain.loss U t := by
  have hp := Real.sqrt_pos.mpr he
  obtain ⟨lo,_,hi⟩ := bound hd ⟨ho,ho.measure_pos _ hne,hf.lt_top⟩ hp hs
  have h := And.intro lo hi
  simp only [Drum.timeScale,Drum.freq,Drum.riesz,
    ite_eq_right (show s ≠ 0 by linarith),← ProductLimit.power d s hp, Real.sq_sqrt he.le,
    add_comm ((d:ℝ)/2) s] at h
  exact h

theorem orderOne (bound : Drum.HeatComparison) {d : ℕ} (hd : 1 ≤ d) : Secant.Means d := by
  intro U ho hne hf E he
  simpa only [mul_one] using bounds bound hd ho hne hf he (le_refl (1:ℝ))

theorem berezin (bound : Drum.HeatComparison) : Product.Berezin := by
  intro d hd U ho hb hn s hs E he
  have h := (bounds bound hd ho hn hb.measure_lt_top.ne he hs).1
  have hs' : 0 < s := by linarith
  have hpos := ProductLimit.loss_nonneg U
    (show 0 < ((d:ℝ)+2*s)/(12*E) by positivity)
  have hw := Product.weyl_pos d hs'.le
  have hr := (div_le_iff₀ (show 0 < Weyl s d * E^(s+(d:ℝ)/2) by positivity)).mp
    (sub_nonneg.mp (hpos.trans h))
  exact hr.trans_eq (by ring)

end Packing.Companion
