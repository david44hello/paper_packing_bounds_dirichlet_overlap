-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.20 - Assign one covering box measurably and prove integrability of both error rows.
module
public import Packing.Core
public import Packing.LowerTrials.Density
public import Packing.LowerTrials.Rows

@[expose] public noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace Packing.LowerTrials
open Filler
variable {d n K J a : ℕ} {R t γ b A C : ℝ} {Z : Cell d}

variable {W : Density d A} {c : Fin n → Fin a → X d}
  {z : X d → X d} {H : ℝ} {I : Finset (Lattice d)}

/-- Pick the first suitable center in a finite list. No assumptions about
tie sets, overlaps, or existence of a box off the support are needed. -/
theorem assign {ι : Type} (center : ι → X d) (box : ι → Set (X d))
    (hm : ∀ i, MeasurableSet (box i)) (s : Finset ι) :
    ∃ z : X d → X d, Measurable z ∧ ∀ x, (∃ i ∈ s, x ∈ box i) →
      ∃ i ∈ s, x ∈ box i ∧ z x = center i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, measurable_const, by simp⟩
  | @insert i s _ ih =>
    obtain ⟨z,hz,h⟩ := ih
    refine ⟨(box i).piecewise (fun _ => center i) z,
      Measurable.piecewise (hm i) measurable_const hz, ?_⟩
    rintro x ⟨j,hj,hx⟩
    by_cases hi : x ∈ box i
    · exact ⟨i, Finset.mem_insert_self _ _, hi, piecewise_eq_of_mem _ _ _ hi⟩
    have hj' := (Finset.mem_insert.mp hj).resolve_left (by rintro rfl; exact hi hx)
    obtain ⟨k,hk,hb,he⟩ := h x ⟨j,hj',hx⟩
    exact ⟨k,Finset.mem_insert_of_mem hk,hb,(piecewise_eq_of_notMem _ _ _ hi).trans he⟩

structure Assignment (W : Density d A) (c : Fin n → Fin a → X d)
    (z : X d → X d) (H b : ℝ) : Prop where
  meas : Measurable z
  near : ∀ᵐ x ∂W.ν, (∃ l k, z x = c l k) ∧ 3 * dist x (z x) ≤ H*b

def row1 (R γ t : ℝ) (I : Finset (Lattice d)) (K : ℕ) (z : X d → X d) (x : X d) :=
  errRow R γ t I (rad K) x (z x)
def row2 (R γ t : ℝ) (I : Finset (Lattice d)) (K : ℕ) (z : X d → X d) (x : X d) :=
  errRow R γ t I (rem K) x (z x)

theorem Assignment.localPhase (h : Assignment W c z H b)
    (hi : mid R t C I) (ht' : t < 1 / 32) (γ : ℝ) (K : ℕ) :
    ∀ᵐ x ∂W.ν, ∃ a : Fin I.card → ℝ, (∀ i, 3 * |a i| ≤ H*b) ∧
      ‖row1 R γ t I K z x‖ ^ 2 + ‖row2 R γ t I K z x‖ ^ 2 =
        ∑ i, (band R γ t I).weight i *
          waveError K ((band R γ t I).radius i) (a i) := by
  filter_upwards [h.near] with x hx
  refine ⟨fun i => angle (frequency R (index I i)) (x - z x), fun i => ?_, rows_norm K x (z x)⟩
  have hm := abs_real_inner_le_norm (direction (frequency R (index I i))) (x - z x)
  rw [norm_direction (hi.nonzero ht' i), one_mul, ← dist_eq_norm] at hm
  exact (mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ) ≤ 3)).trans hx.2

theorem Assignment.integrable (h : Assignment W c z H b)
    (hi : mid R t C I) (ht' : t < 1 / 32) (γ : ℝ)
    (hK : 1 ≤ K) (hk : H*b ≤ K) {w : Coeff d} (hw : ‖w‖ = 1) :
    MemLp (fun x => ⟪row1 R γ t I K z x,w⟫_ℂ) 2 W.ν ∧
    MemLp (fun x => ⟪row2 R γ t I K z x,w⟫_ℂ) 2 W.ν := by
  let B := band R γ t I
  let M := ∑ i, B.weight i * ((H*b)^2 * (B.radius i ^ 2 - 1)^2 + err H b K ^ 2)
  have hh : ∀ᵐ x ∂W.ν, ‖row1 R γ t I K z x‖ ^ 2 + ‖row2 R γ t I K z x‖ ^ 2 ≤ M := by
    filter_upwards [h.localPhase hi ht' γ K] with x hx
    obtain ⟨a,ha,he⟩ := hx
    rw [he]
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (B.weight_nonneg i)
    apply add_le_add (radial_bound (B.radius_nonneg i) (by linarith [ha i, abs_nonneg (a i)]))
    exact pow_le_pow_left₀ (norm_nonneg _) (taylor_bound hK hk
      (z := Complex.I * a i) (by simpa using ha i)) 2
  have bound (v : Coeff d) (hv : ‖v‖ ^ 2 ≤ M) : ‖⟪v,w⟫_ℂ‖ ≤ Real.sqrt M := by
    simpa only [hw,mul_one] using (norm_inner_le_norm (𝕜 := ℂ) v w).trans
      (mul_le_mul_of_nonneg_right (Real.le_sqrt_of_sq_le hv) (norm_nonneg _))
  constructor
  · apply MemLp.of_bound (err_measurable h.meas (err := rad K)
      (fun r => by unfold rad wave; fun_prop) w).aestronglyMeasurable (Real.sqrt M)
    filter_upwards [hh] with x hx
    exact bound _ ((le_add_of_nonneg_right (sq_nonneg _)).trans hx)
  · apply MemLp.of_bound (err_measurable h.meas (err := rem K)
      (fun r => by unfold rem taylor wave; fun_prop) w).aestronglyMeasurable (Real.sqrt M)
    filter_upwards [hh] with x hx
    exact bound _ ((le_add_of_nonneg_left (sq_nonneg _)).trans hx)

end Packing.LowerTrials
