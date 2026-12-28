-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Packing.Rigid
public import Packing.Disjoint
public import Packing.Rescale
public import HeatDomain.Gain

@[expose] public noncomputable section
open MeasureTheory Bornology Filter Set Topology
open scoped Function
namespace Packing

open HeatDomain (testGain recovered)
variable {d m : ℕ} {U S : Set (X d)} {s k q : ℝ} {P F : Fin m → Set (X d)}

theorem recovered_scale (ho : IsOpen U) (hb : IsBounded U) (hk : 0 < k) :
    recovered (dilate k U) 1 = k^d * recovered U (1/k^2) := by
  change vol (dilate k U) - loss (dilate k U) = k^d * (vol U - HeatDomain.loss U (1/k^2))
  rw [Boxes.vol_scale U hk, loss_ratio_dilate ho hb hk, mul_sub]

theorem motion_recovers (ho : IsOpen U) (hb : IsBounded U) (hs : 0 < s) (f : X d ≃ᵢ X d) :
    recovered (f '' U) s ≤ recovered U s := by
  apply HeatDomain.recovered_le_of_testGain_le (show IsOpen (f '' U) from
    f.toHomeomorph.isOpenMap _ ho) (f.isometry.lipschitzWith.isBounded_image hb).measure_lt_top.ne hs
  intro v hv
  have hv' := Motion.preserved f.symm hv
  rw [Motion.undo] at hv'
  have h := HeatDomain.testGain_le_recovered ho hb.measure_lt_top.ne hs hv'
  rw [testGain, Motion.integral, Motion.mass, Motion.energy _ hv.1] at h
  exact h

theorem retained_volume (h : copies U S P) (ho : IsOpen U) (hb : IsBounded U)
    (hs : IsBounded S) (hF : ∀ i, IsOpen (F i)) (hf : ∀ i, F i ⊆ P i)
    (hpair : Pairwise (Disjoint on F)) (ht : 0 < s) :
    recovered (⋃ i, F i) s ≤ (m : ℝ) * recovered U s := by
  have hbo (i) := hs.subset (h i).1
  apply HeatDomain.recovered_le_of_testGain_le (isOpen_iUnion hF)
    (hs.subset (iUnion_subset fun i => (hf i).trans (h i).1)).measure_lt_top.ne ht
  intro v hv
  have hx (i) : testGain s ((F i).indicator v) ≤ recovered U s := by
    have hv' := indicator_mem_testFunctions hF hpair hv i
    have hle := HeatDomain.testGain_le_recovered (h.opens ho i) (hbo i).measure_lt_top.ne ht
      (HeatDomain.testFunctions_mono (hf i) hv')
    obtain ⟨f,hf'⟩ := (h i).2
    rw [hf'] at hle
    exact hle.trans (motion_recovers ho hb ht f)
  calc
    _ = ∑ i, testGain s ((F i).indicator v) := by
      simp only [testGain, integral_eq_sum_integral_indicator hF hpair hv,
        mass_eq_sum_mass_indicator hF hpair hv, energy_eq_sum_energy_indicator hF hpair hv,
        Finset.mul_sum, Finset.sum_sub_distrib]
    _ ≤ ∑ _i : Fin m, recovered U s := Finset.sum_le_sum fun i _ => hx i
    _ = _ := by simp

/-- Increasing the frequency by at most half retains at least four ninths
of the normalized volume loss. -/
theorem compare_loss (U : Set (X d)) (hk : 0 < k) (hq : 0 < q) (hqk : q ≤ (3/2)*k) :
    4/9 * HeatDomain.loss U (1/k^2) ≤ HeatDomain.loss U (1/q^2) := by
  have ha : (4/9) * (1/k^2) ≤ 1/q^2 := by
    field_simp
    nlinarith [mul_self_le_mul_self hq.le hqk]
  refine le_csInf ⟨_,0,(HeatDomain.testFunctions U).zero_mem,rfl⟩ ?_
  rintro _ ⟨v,hv,rfl⟩
  have h : HeatDomain.loss U (1/k^2) ≤ HeatDomain.cost U (1/k^2) v := by
    apply csInf_le _ (show HeatDomain.cost U (1/k^2) v ∈ HeatDomain.cost U (1/k^2) ''
      (HeatDomain.testFunctions U : Set (X d → ℝ)) from ⟨v,hv,rfl⟩)
    refine ⟨0,?_⟩
    rintro _ ⟨u,_,rfl⟩
    exact HeatDomain.cost_nonneg U (by positivity) u
  have hi : 0 ≤ ∫ x in U, (1-v x)^2 := integral_nonneg fun x => sq_nonneg _
  refine (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 4/9)).trans ?_
  unfold HeatDomain.cost
  linarith only [hi, mul_le_mul_of_nonneg_right ha (energy_nonneg v)]

theorem relative_loss_eq (ho : IsOpen U) (hb : IsBounded U) (hk : 0 < k) (ρ : ℝ) :
    relativeLoss U k ρ =
      max (1-ρ) 0 + min 1 ρ * (HeatDomain.loss U (1/k^2) / vol U) := by
  rw [relativeLoss, loss_ratio_dilate ho hb hk, Boxes.vol_scale U hk,
    mul_div_mul_left _ _ (pow_pos hk d).ne']

end Packing
