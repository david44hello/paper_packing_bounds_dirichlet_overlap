-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Packing.Core

@[expose] public noncomputable section
namespace Packing

open MeasureTheory Set

variable {d : ℕ}

/-- The discriminant bound for a nonnegative quadratic, including the
degenerate case in which the quadratic coefficient vanishes. -/
theorem torsion_quadratic_bound {v i m : ℝ}
    (hv : 0 ≤ v)
    (h : ∀ t : ℝ, 0 ≤ m - 2 * t * i + v * t ^ 2) :
    i ^ 2 ≤ v * m := by
  rcases hv.eq_or_lt with hv₀ | hvpos
  · subst v
    by_cases hi : i = 0
    · simp [hi]
    have ht := h ((m + 1) / (2 * i))
    have he : 2 * ((m + 1) / (2 * i)) * i = m + 1 := by
      field_simp [hi]
    rw [he, zero_mul, add_zero] at ht
    linarith only [ht]
  · apply sub_nonneg.mp
    calc
      0 ≤ v * (m - 2 * (i / v) * i + v * (i / v) ^ 2) :=
        mul_nonneg hvpos.le (h (i / v))
      _ = v * m - i ^ 2 := by
        field_simp [hvpos.ne']
        ring

/-- Cauchy–Schwarz for the integral functional on compact smooth tests,
obtained by integrating the square of `u - t` over the domain. -/
theorem integral_sq_le_vol_mul_mass {U : Set (X d)}
    (hU : IsOpen U) (hB : Bornology.IsBounded U)
    {u : X d → ℝ} (hu : u ∈ HeatDomain.testFunctions U) :
    (∫ x, u x) ^ 2 ≤ vol U * HeatDomain.mass u := by
  have hcont : Continuous u := hu.1.continuous
  have hsupp : tsupport u ⊆ U := hu.2.2
  have hzero (x : X d) (hx : x ∉ U) : u x = 0 := by
    by_contra hne
    have hx' : x ∈ Function.support u := hne
    exact hx (hsupp (subset_closure hx'))

  -- Restriction to U preserves the integrals of functions vanishing off U.
  have restrict_eq (f : X d → ℝ) (hf : ∀ x, x ∉ U → f x = 0) :
      (∫ x in U, f x) = ∫ x, f x := by
    have hind : U.indicator f = f := by
      funext x
      by_cases hx : x ∈ U
      · simp [Set.indicator, hx]
      · simp [Set.indicator, hx, hf x hx]
    rw [← integral_indicator hU.measurableSet, hind]

  have hI : (∫ x in U, u x) = ∫ x, u x :=
    restrict_eq u hzero
  have hM : (∫ x in U, (u x) ^ 2) = HeatDomain.mass u := by
    unfold HeatDomain.mass
    apply restrict_eq (fun x => (u x) ^ 2)
    intro x hx
    simp [hzero x hx]

  -- Boundedness gives a compact closure on which every continuous
  -- real-valued function is integrable.
  have hInt (f : X d → ℝ) (hf : Continuous f) :
      Integrable f (volume.restrict U) := by
    have hcl : IntegrableOn f (closure U) volume :=
      hf.continuousOn.integrableOn_compact hB.isCompact_closure
    exact hcl.mono_set subset_closure

  have hvol : 0 ≤ vol U := ENNReal.toReal_nonneg
  refine torsion_quadratic_bound hvol ?_
  intro t
  have hsq := hInt (fun x => (u x) ^ 2) (hcont.pow 2)
  have hlin := hInt (fun x => 2 * t * u x) (continuous_const.mul hcont)
  have hc := hInt (fun _ : X d => t ^ 2) continuous_const
  calc
    0 ≤ ∫ x in U, (u x - t) ^ 2 :=
      integral_nonneg fun x => sq_nonneg _
    _ = ∫ x in U, ((u x) ^ 2 - 2 * t * u x + t ^ 2) := by
      apply integral_congr_ae
      filter_upwards with x
      ring
    _ = HeatDomain.mass u - 2 * t * (∫ x, u x) + vol U * t ^ 2 := by
      rw [integral_add (show Integrable (fun x => u x ^ 2 - 2 * t * u x) (volume.restrict U) from hsq.sub hlin) hc, integral_sub hsq hlin,
        integral_const_mul, hM, hI, setIntegral_const, smul_eq_mul]
      rfl

/-- A uniform mass-energy inequality bounds torsion by its constant
times the volume of the domain. -/
theorem torsion_le_of_mass_le_energy {U : Set (X d)}
    (hU : IsOpen U) (hB : Bornology.IsBounded U)
    {C : ℝ} (hC : 0 < C)
    (hP : ∀ u ∈ HeatDomain.testFunctions U,
      HeatDomain.mass u ≤ C * HeatDomain.energy u) :
    torsion U ≤ C * vol U := by
  have hvol : 0 ≤ vol U := ENNReal.toReal_nonneg
  unfold torsion
  apply csSup_le
  · exact ⟨_, (0 : X d → ℝ), (HeatDomain.testFunctions U).zero_mem, rfl⟩
  · rintro _ ⟨u, hu, rfl⟩
    change u ∈ HeatDomain.testFunctions U at hu
    change (∫ x, u x) ^ 2 / HeatDomain.energy u ≤ C * vol U
    have hE : 0 ≤ HeatDomain.energy u := by
      unfold HeatDomain.energy
      exact integral_nonneg fun x =>
        Finset.sum_nonneg fun i _ => sq_nonneg _
    rcases hE.eq_or_lt with hE₀ | hEpos
    · rw [← hE₀, div_zero]
      exact mul_nonneg hC.le hvol
    · apply (div_le_iff₀ hEpos).2
      calc
        (∫ x, u x) ^ 2 ≤ vol U * HeatDomain.mass u :=
          integral_sq_le_vol_mul_mass hU hB hu
        _ ≤ vol U * (C * HeatDomain.energy u) :=
          mul_le_mul_of_nonneg_left (hP u hu) hvol
        _ = C * vol U * HeatDomain.energy u := by ring

end Packing
