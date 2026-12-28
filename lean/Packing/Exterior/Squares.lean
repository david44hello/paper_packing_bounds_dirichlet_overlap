-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Realize the successive splits as one square partition and verify its exact pointwise IMS formula.
module
public import Packing.Core
public import Packing.Exterior.Estimate

@[expose] public noncomputable section
open MeasureTheory Set Metric Filter Topology
open scoped ContDiff ENNReal
namespace Packing.Exterior
open Stability
variable {d n : ℕ}

/-- The multipliers for the retained cells and the final exterior cell.
At each insertion one splits the exterior multiplier already constructed.
The full sum of angle energies is a common upper bound on the true IMS cost. -/
structure Partition (θ : Fin n → X d → ℝ) (s : Finset (Fin n)) where
  piece : Fin n → X d → ℝ
  rem : X d → ℝ
  smooth : ∀ i ∈ s, ContDiff ℝ ∞ (piece i)
  remSmooth : ContDiff ℝ ∞ rem
  sub : ∀ i ∈ s, tsupport (piece i) ⊆ tsupport (waveS (θ i))
  remSub : ∀ i ∈ s, tsupport rem ⊆ tsupport (waveC (θ i))
  unit : ∀ x, (∑ i ∈ s, (piece i x)^2) + (rem x)^2 = 1
  bound : ∀ x, (∑ i ∈ s, gradSq (piece i) x) + gradSq rem x ≤ penalty θ s x
  ims : ∀ (u : X d → ℝ), ContDiff ℝ ∞ u → ∀ x,
    (∑ i ∈ s, gradSq (piece i * u) x) + gradSq (rem * u) x =
      gradSq u x + ((∑ i ∈ s, gradSq (piece i) x) + gradSq rem x) * u x ^ 2

theorem partition {θ : Fin n → X d → ℝ} (h : ∀ i, ContDiff ℝ ∞ (θ i))
    (s : Finset (Fin n)) : Nonempty (Partition θ s) := by
  induction s using Finset.induction_on with
  | empty =>
    have he (x : X d) : gradSq (1 : X d → ℝ) x = 0 := by
      change gradSq (fun _ : X d => (1 : ℝ)) x = 0
      simp [gradSq]
    refine ⟨⟨0, 1, by simp, contDiff_const, by simp, by simp, by simp, ?_, ?_⟩⟩
    · simp [he,penalty]
    · simp [he]
  | @insert i s hi ih =>
    obtain ⟨p⟩ := ih
    let f := Function.update p.piece i (waveS (θ i) * p.rem)
    have fi : f i = waveS (θ i) * p.rem := Function.update_self ..
    have fs (j) (hj : j ∈ s) : f j = p.piece j :=
      Function.update_of_ne (show j ≠ i from fun e => hi (e ▸ hj)) _ _
    have sum_eq (L : (X d → ℝ) → ℝ) : (∑ j ∈ insert i s, L (f j)) =
        L (waveS (θ i) * p.rem) + ∑ j ∈ s, L (p.piece j) := by
      rw [Finset.sum_insert hi,fi]
      exact congrArg (_ + ·) (Finset.sum_congr rfl fun j hj => congrArg L (fs j hj))
    have split (u : X d → ℝ) (hu : ContDiff ℝ ∞ u) (x) :
        gradSq (waveS (θ i) * u) x + gradSq (waveC (θ i) * u) x =
          gradSq u x + gradSq (θ i) x * u x ^ 2 := grad_split (h i) hu x
    refine ⟨⟨f, waveC (θ i) * p.rem, ?_, (h i).cos.mul p.remSmooth, ?_, ?_, ?_, ?_, ?_⟩⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl|h'
      · rw [fi]
        exact (h _).sin.mul p.remSmooth
      · rw [fs j h']
        exact p.smooth j h'
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl|h'
      · rw [fi]
        exact tsupport_mul_subset_left
      · rw [fs j h']
        exact p.sub j h'
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl|h'
      · exact tsupport_mul_subset_left
      · exact tsupport_mul_subset_right.trans (p.remSub j h')
    · intro x
      rw [sum_eq (fun v => (v x)^2)]
      simp only [Pi.mul_apply,waveS,waveC,mul_pow]
      linear_combination p.unit x + (p.rem x)^2 * Real.sin_sq_add_cos_sq (θ i x)
    · intro x
      rw [sum_eq (fun v => gradSq v x)]
      have ht : (p.rem x)^2 ≤ 1 := by
        rw [← p.unit x]
        exact le_add_of_nonneg_left (Finset.sum_nonneg fun j _ => sq_nonneg _)
      have he : penalty θ (insert i s) x = gradSq (θ i) x + penalty θ s x :=
        Finset.sum_insert hi
      rw [he]
      linarith only [p.bound x,split p.rem p.remSmooth x,
        mul_le_of_le_one_right (grad_nonneg (θ i) x) ht]
    · intro u hu x
      rw [sum_eq (fun v => gradSq (v * u) x), sum_eq (fun v => gradSq v x),
        mul_assoc (waveS (θ i)), mul_assoc (waveC (θ i))]
      have hs := split (p.rem * u) (p.remSmooth.mul hu) x
      rw [Pi.mul_apply,mul_pow] at hs
      linear_combination hs + p.ims u hu x - u x ^ 2 * split p.rem p.remSmooth x

/-- Specialize the full square partition to the common covering. The same
penalty A bounds its error pointwise and is used in both count inequalities. -/
theorem Cubes.square {S : Set (X d)} {C Q : Fin n → Set (X d)} {K b : ℝ}
    (h : Cubes S K b C Q) (ho : IsOpen S) (hb : Bornology.IsBounded S)
    (hp : 0 < b) (F : Set (X d)) :
    ∃ p : Partition (angles S C b) Finset.univ,
      (∀ i, F ∩ tsupport (p.piece i) ⊆ kept F (Q i) (smooth S b)) ∧
      F ∩ tsupport p.rem ⊆ rest F (fun i => outside (C i) (smooth S b)) Finset.univ ∧
      ∀ x, (∑ i, gradSq (p.piece i) x) + gradSq p.rem x ≤ A S C b x := by
  obtain ⟨p⟩ := partition (h.angle_diff ho hb hp) Finset.univ
  have hg := (smooth_diff ho hb hp).continuous
  refine ⟨p, fun i _ hx => keep_sub hp (h.depth i) hg
    ⟨hx.1,p.sub i (Finset.mem_univ i) hx.2⟩, ?_, p.bound⟩
  intro x hx
  exact ⟨hx.1,mem_iInter₂.mpr fun i hi =>
    outside_sub hp (C i) hg (fun y => (smooth_mem ho hp y).2) (p.remSub i hi hx.2)⟩

end Packing.Exterior
