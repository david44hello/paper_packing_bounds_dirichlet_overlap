-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Packing.Core
public import Packing.PhaseCosts.Uniform

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
namespace Packing.PhaseCosts
open Classical Stability GramFactor Stability.Fourier Stability.Diagonal
variable {d : ℕ} {R τ M l : ℝ} {κ : Cutoffs} {f U : X d → ℝ}

variable {S : Finset (Stability.Lattice d)} {T : Modeset d}

variable {F G : X (d+1) → ℝ} {n : ℕ} {h δ : ℝ} {D : Disk d R τ}


theorem fine_grid {r R : ℝ} (hr : 0 < R) (hp : 0 < r) :
    ∃ n : ℕ, 0 < n ∧ ∃ h : ℝ, 0 < h ∧ (n:ℝ)*h = R ∧ h ≤ r := by
  obtain ⟨n,hn⟩ := exists_nat_gt (R/r)
  have hn' := (div_pos hr hp).trans hn
  refine ⟨n,Nat.cast_pos.mp hn',R/n,div_pos hr hn',mul_div_cancel₀ _ hn'.ne',?_⟩
  exact (div_le_iff₀' hn').mpr ((div_lt_iff₀ hp).mp hn).le

/-- A separate uniform step approximation for each finite trial space.
The mesh may depend on the strict margin, the fields and the trial space. -/
theorem normed_steps {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [ProperSpace E]
    (hr : 0 < R) (ht : 0 < τ) (hl : 0 < l)
    (hT : ∀ p ∈ T, tailMode p ∈ D.S)
    (hf : Potential (cube (d+1) R) F 1) (hu : Potential (cube (d+1) R) G M)
    (x : E →ₗ[ℂ] Coeff d) (hz : ∀ v, atZero D.S T (x v) = 0)
    (hn : ∀ v, v ≠ 0 → inside κ R l F G T (x v) < 0) :
    ∃ s : Steps D.S D.b (D.p κ) R (R * Stability.average R F) (R * Stability.average R G)
      (variation κ * (R * Stability.average R F)),
      ∀ v, v ≠ 0 → stepForm (axialPath D T hr x hz)
        s.h s.n (stepSquare D.b l s.W s.U) v < 0 := by
  let B := 2*l*(R * Stability.average R F) + 8*(R * Stability.average R G)
  have hB : 0 ≤ B := by
    have hs := mean_nonneg hr hf
    have hg := mean_nonneg hr hu
    unfold B
    positivity
  have hc : Continuous (fun v => R * inside κ R l F G T (x v)) :=
    continuous_const.mul (cont_inside hr hf hu x T κ l)
  obtain ⟨δ,hδ,hmargin⟩ := strict_margin hc
    (fun v hv => mul_neg_of_pos_of_neg hr (hn v hv)) B hB
  obtain ⟨r₁,h₁,hp⟩ := uniform_oscillation R T (D.p κ) x hδ
  obtain ⟨r₂,h₂,hq⟩ := uniform_oscillation R T (S := D.S) (fun _ => 1) x hδ
  obtain ⟨n,hn',h,hh,hR,hle⟩ := fine_grid hr (lt_min h₁ h₂)
  obtain ⟨g⟩ := exists_grid D κ hr ht hf hu hn' hh hR
  let Z := axialPath D T hr x hz
  let A := stepSquare D.b l g.s.W g.s.U
  have hunit (v : E) (hv : ‖v‖ = 1) : stepForm Z g.s.h g.s.n A v < 0 :=
    lt_of_le_of_lt (trial_bound (hz := hz) hr ht hl hT hf hu g v
      (hp h (hle.trans (min_le_left _ _)) v hv) (hq h (hle.trans (min_le_right _ _)) v hv))
      (hmargin v hv)
  refine ⟨g.s,fun v hv => ?_⟩
  let c := ((‖v‖:ℂ)⁻¹)
  have hnorm : ‖c • v‖ = 1 := by
    rw [norm_smul,show ‖c‖ = ‖v‖⁻¹ by simp [c],inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  have hneg := hunit (c • v) hnorm
  rw [step_smul] at hneg
  exact neg_of_mul_neg_right hneg (sq_nonneg _)

/-- The torus-to-step passage in the packing paper, version 1, §3.1 and the first part of Lemma 3.3. -/
theorem stepApproximation (d : ℕ) (κ : Cutoffs) : StepApproximation d κ := by
  intro R τ M l hr hτ _ _ hl D T hT F G hf hu E _ _ _ x hz hn
  let e := (Module.finBasis ℂ E).equivFun.symm
  let y := x.comp e.toLinearMap
  have hy (v) : atZero D.S T (y v) = 0 := hz (e v)
  have hv (v) (h : v ≠ 0) : inside κ R l F G T (y v) < 0 :=
    hn (e v) (e.map_ne_zero_iff.mpr h)
  have hr' := zero_lt_one.trans_le hr
  have ht := (inv_pos.mpr hr').trans_le hτ
  obtain ⟨s,hs⟩ := normed_steps hr' ht hl.1 hT hf hu y hy hv
  refine ⟨s,fun v h => ?_⟩
  have h' := hs (e.symm v) (e.symm.map_ne_zero_iff.mpr h)
  simpa only [stepForm,axialPath,LinearMap.comp_apply,y,
    LinearEquiv.coe_toLinearMap,LinearEquiv.apply_symm_apply] using h'

end Packing.PhaseCosts
