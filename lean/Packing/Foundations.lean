-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Packing.Configurations
public import Packing.Volume
public import Packing.Width
public import Packing.Compactness
public import Packing.Restrictions
public import Packing.HeatRate

@[expose] public noncomputable section
open MeasureTheory Bornology Filter Set Topology
open scoped Function
namespace Packing

variable {d : ℕ} {U : Set (X d)}

theorem L_pos (d : ℕ) : 0 < L d := by
  unfold L Weyl
  positivity

theorem vol_pos (ho : IsOpen U) (hb : IsBounded U) (hne : U.Nonempty) : 0 < vol U :=
  ENNReal.toReal_pos (ho.measure_pos volume hne).ne' hb.measure_lt_top.ne

theorem torsion_nonneg (U : Set (X d)) : 0 ≤ torsion U := by
  apply Real.sSup_nonneg
  rintro _ ⟨u, _, rfl⟩
  exact div_nonneg (sq_nonneg _) (integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem chord_nonneg (U : Set (X d)) (e : X d) : 0 ≤ chord U e :=
  integral_nonneg fun _ => ENNReal.toReal_nonneg

theorem penalty_mono (d : ℕ) {α β : ℝ} (ha : 0 ≤ α) (hab : α ≤ β) :
    penalty d α ≤ penalty d β :=
  Real.rpow_le_rpow ha hab (by positivity)

theorem penalty_small {d : ℕ} (hd : 2 ≤ d) (C η : ℝ) (hη : 0 < η) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ η ∧ C * penalty d ε ≤ η := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hp : 0 < 1 / (2 * (d : ℝ)) := by positivity
  have hc : Continuous (fun x => C * penalty d x) :=
    continuous_const.mul (continuous_id.rpow_const (fun _ => Or.inr hp.le))
  have ht : Tendsto (fun x => C * penalty d x) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [penalty, Real.zero_rpow hp.ne', mul_zero] using hc.continuousWithinAt (x := 0)
      (s := Ioi (0 : ℝ)) |>.tendsto
  have hp' : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x := self_mem_nhdsWithin
  have hu : ∀ᶠ x : ℝ in 𝓝[>] 0, x < η := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hη)
  obtain ⟨ε,hpos,hε,hsmall⟩ := (hp'.and (hu.and (ht.eventually (gt_mem_nhds hη)))).exists
  exact ⟨ε,hpos,hε.le,hsmall.le⟩

end Packing
