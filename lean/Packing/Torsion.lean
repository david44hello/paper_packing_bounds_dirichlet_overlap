-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Packing.Foundations

@[expose] public noncomputable section
open MeasureTheory Bornology Filter Set Topology
open scoped Function
namespace Packing

variable {d m : ℕ} {U : Set (X d)}

theorem bounded_gap (hd : 1 ≤ d) (hb : IsBounded U) :
    ∃ C : ℝ, 0 < C ∧ ∀ u ∈ HeatDomain.testFunctions U,
      HeatDomain.mass u ≤ C * HeatDomain.energy u := by
  obtain ⟨R,hR,hx⟩ := hb.exists_pos_norm_le
  let z : X d := EuclideanSpace.single ⟨0,hd⟩ (3*R)
  have hz : ‖z‖ = 3*R := by simp [z, abs_of_pos hR]
  have hsep (x) (h : x ∈ U) (h' : x-z ∈ U) : False := by
    have htri := norm_sub_le x (x-z)
    rw [sub_sub_cancel] at htri
    linarith [hx x h, hx _ h']
  exact ⟨4*‖z‖^2, by rw [hz]; positivity, fun _ hu => Translation.gap z hsep hu⟩

theorem energy_nonneg (u : X d → ℝ) : 0 ≤ HeatDomain.energy u :=
  integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- The variational supremum has a finite upper bound on every bounded open domain. -/
theorem torsion_control (hd : 1 ≤ d) (ho : IsOpen U) (hb : IsBounded U) :
    ∃ A : ℝ, ∀ u ∈ HeatDomain.testFunctions U, (∫ x, u x)^2 ≤ A * HeatDomain.energy u := by
  obtain ⟨C,_,hC⟩ := bounded_gap hd hb
  refine ⟨vol U * C, fun u hu => ?_⟩
  rw [mul_assoc]
  exact (integral_sq_le_vol_mul_mass ho hb hu).trans
    (mul_le_mul_of_nonneg_left (hC u hu) ENNReal.toReal_nonneg)

theorem torsion_bound_iff {A : ℝ} (hd : 1 ≤ d) (ho : IsOpen U) (hb : IsBounded U)
    (ha : 0 ≤ A) : torsion U ≤ A ↔
      ∀ u ∈ HeatDomain.testFunctions U, (∫ x, u x)^2 ≤ A * HeatDomain.energy u := by
  obtain ⟨B,hB⟩ := torsion_control hd ho hb
  constructor
  · intro ht u hu
    rcases (energy_nonneg u).eq_or_lt with he|he
    · specialize hB u hu
      rw [← he, mul_zero] at hB ⊢
      exact hB
    apply (div_le_iff₀ he).mp
    refine le_trans (le_csSup ?_ ?_) ht
    · refine ⟨max B 0, ?_⟩
      rintro _ ⟨v,hv,rfl⟩
      change (∫ x, v x)^2 / HeatDomain.energy v ≤ max B 0
      rcases (energy_nonneg v).eq_or_lt with hz|hp
      · rw [← hz,div_zero]
        exact le_max_right _ _
      exact ((div_le_iff₀ hp).mpr (hB v hv)).trans (le_max_left _ _)
    · exact ⟨u, hu, rfl⟩
  · intro h
    refine csSup_le ⟨_, (0 : X d → ℝ), (HeatDomain.testFunctions U).zero_mem, rfl⟩ ?_
    rintro _ ⟨u,hu,rfl⟩
    change (∫ x, u x)^2 / HeatDomain.energy u ≤ A
    rcases (energy_nonneg u).eq_or_lt with he|he
    · rw [← he,div_zero]
      exact ha
    exact (div_le_iff₀ he).mpr (h u hu)

theorem torsion_mono (hd : 1 ≤ d) {V : Set (X d)} (ho : IsOpen U)
    (hv : IsOpen V) (hb : IsBounded V) (h : U ⊆ V) : torsion U ≤ torsion V := by
  apply (torsion_bound_iff hd ho (hb.subset h) (torsion_nonneg V)).mpr
  intro u hu
  exact (torsion_bound_iff hd hv hb (torsion_nonneg V)).mp le_rfl u
    ⟨hu.1,hu.2.1,hu.2.2.trans h⟩

private lemma dual_quadratic {i a e : ℝ} (ha : 0 ≤ a) (he : 0 ≤ e)
    (h : i^2 ≤ a*e) (t : ℝ) : 0 ≤ a - 2*t*i + e*t^2 := by
  rcases he.eq_or_lt with hz|hp
  · rw [← hz,mul_zero] at h
    have hi : i = 0 := by nlinarith
    simpa [← hz,hi] using ha
  apply nonneg_of_mul_nonneg_left _ hp
  nlinarith only [sq_nonneg (e*t-i),h]

/-- A disjoint open union has torsion at most the sum of that of its pieces,
even when some pieces are empty or their boundaries meet. -/
theorem torsion_union_le (hd : 1 ≤ d) {P : Fin m → Set (X d)}
    (ho : ∀ i, IsOpen (P i)) (hb : ∀ i, IsBounded (P i))
    (hdis : Pairwise (Disjoint on P)) :
    torsion (⋃ i, P i) ≤ ∑ i, torsion (P i) := by
  apply (torsion_bound_iff hd (isOpen_iUnion ho) (isBounded_iUnion.mpr hb)
    (Finset.sum_nonneg fun _ _ => torsion_nonneg _)).mpr
  intro u hu
  rw [mul_comm]
  apply torsion_quadratic_bound (energy_nonneg u)
  intro t
  rw [integral_eq_sum_integral_indicator ho hdis hu, energy_eq_sum_energy_indicator ho hdis hu,
      Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_nonneg fun i _ => dual_quadratic (torsion_nonneg _) (energy_nonneg _)
    ((torsion_bound_iff hd (ho i) (hb i) (torsion_nonneg _)).mp le_rfl _
      (indicator_mem_testFunctions ho hdis hu i)) t

end Packing
