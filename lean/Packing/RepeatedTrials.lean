-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Repeated Fourier trials for the cube estimate in section 3.
module
public import Packing.Core
public import Packing.RepeatedTrials.Defect

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ComplexConjugate InnerProductSpace
namespace Packing.RepeatedTrials
open Classical Stability
variable {d n k r : ℕ} {R b A δ M : ℝ}

open Stability.Fourier

theorem slack (hR : 0 < R) {G : Set (X d)} (hG : G ⊆ cube d R)
    {W : X d → ℝ} (hW : Potential (cube d R) W M)
    {η ρ : ℝ} (hη : 0 < η) (B : BasisTests G W η n)
    (hρ : ρ ≤ 1/2) (hsmall : 2*η + (1 + M^2/η)*ρ ≤ δ/4 * floorMass b / 2)
    (hb : b ∈ Ioo (0 : ℝ) (1/8)) (hδ : 0 < δ) (x : Block n) (I : Finset (Lattice d))
    (hi : (R^d)⁻¹ * sumSq x - projMass I (coeffMap R B.e x) ≤ ρ * ((R^d)⁻¹ * sumSq x))
    (hr : retained R b (embed I (coeffMap R B.e x))) :
    let u := embed I (coeffMap R B.e x)
    freeForm R u - potentialForm R W u ≤ δ / 4 * weightForm R b u := by
  intro u
  have hm := (mass_errors hR hG B I hρ x hi).2.1
  have hv := (mul_le_mul_of_nonneg_left hm (floor_pos hb).le).trans (retained_mass hR hb _ _ hr)
  apply le_of_mul_le_mul_right _ (pow_pos hR d)
  refine (cost_bound hR hG hW hη B x I hρ hi).trans
    ((mul_le_mul_of_nonneg_right hsmall (sumSq_nonneg x)).trans ?_)
  rw [mul_assoc (δ/4)]
  exact le_trans (le_of_eq (by ring : δ/4 * floorMass b / 2 * sumSq x =
    δ/4 * (floorMass b * (sumSq x / 2)))) (mul_le_mul_of_nonneg_left hv (by positivity))

/-- Complexify a near-minimizing smooth space and project to one finite window.
The window controls both its lost mass and the weak divergence test on every
low output. The map stays injective before the separate shell constraints. -/
theorem approximation (d : ℕ) (κ : Cutoffs) : Approximation d κ := by
  intro R hR G ho hg M hM W hW n ht Z v b δ hb hδ
  have hr := zero_lt_one.trans_le hR
  have hf := floor_pos hb
  let η := δ * floorMass b / 32
  have hη : 0 < η := by unfold η; positivity
  let ρ := min (1/2) (η / (1 + M^2 / η))
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hsmall : 2*η + (1 + M^2/η)*ρ ≤ δ/4 * floorMass b / 2 := by
    have hh := (le_div_iff₀ (by positivity : 0 < 1 + M^2 / η)).mp
      (show ρ ≤ η / (1 + M^2/η) from min_le_right _ _)
    linarith only [hh,hη,show η = δ * floorMass b / 32 from rfl]
  obtain ⟨B⟩ := basis_tests ht hη
  obtain ⟨Q,hQ⟩ := low_finite d hR
  obtain ⟨I,hi,hres⟩ := ((common_mass hr hg B hρ).and
    (common_residual hr ho hg v B.e Q (show 0 < (floorMass b)^2 / 16 * (R^d)⁻¹ by
      positivity))).exists
  let L := (embed I).comp (coeffMap R B.e)
  have hm (x) : sumSq x / 2 ≤ projMass I (coeffMap R B.e x) * R^d :=
    (mass_errors hr hg B I (min_le_left _ _) x (hi x)).2.1
  have hinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro x hx
    have hz (p) (hp : p ∈ I) : coeffMap R B.e x p = 0 := by
      rw [← embed_at (coeffMap R B.e x) hp]
      exact congrArg (fun a : Modes d => a p) hx
    have he : projMass I (coeffMap R B.e x) = 0 := Finset.sum_eq_zero fun p hp => by
      simp [hz p hp]
    apply sumSq_zero
    have h := hm x
    rw [he,zero_mul] at h
    linarith only [h,sumSq_nonneg x]
  refine ⟨LinearMap.range L,inferInstance,?_,?_⟩
  · rw [LinearMap.finrank_range_of_inj hinj]
    simp [Block]
  · rintro _ ⟨x,rfl⟩ hx
    exact ⟨slack hr hg hW hη B (min_le_left _ _) hsmall hb hδ x I (hi x) hx,
      small_defect κ hr hg hb v B I Q hQ hres x (hm x) hx⟩

/-- Repeated Dirichlet trials for the cube stability proof, §§3.4–3.5. -/
theorem repetition (hd : 2 ≤ d) (κ : Cutoffs) : ∃ K : ℝ, 0 < K ∧ Repetition d κ K :=
  repetition_of_approximation hd κ (approximation d κ)

/-- The repetition argument in the form used by the stability reduction. -/
theorem for_localized (hd : 2 ≤ d) : ∀ κ : Cutoffs, ∃ K : ℝ, Repetition d κ K := by
  intro κ
  obtain ⟨K,_,h⟩ := repetition hd κ
  exact ⟨K,h⟩

end Packing.RepeatedTrials
