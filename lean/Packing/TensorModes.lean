-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.20 - Resolve the counted Dirichlet space in the phased product basis of section 5.
module
public import Packing.Core
public import Packing.TensorModes.Column
public import Packing.TensorModes.Energy
public import Packing.Product

/-!
# Product expansion for the counted space in the packing paper, version 1, section 5

The physical trial space comes from `Shell.mode_family` at the inclusive
cutoff k². Compact approximation is taken on F before passage to the
half-open product box. The sampled coordinates are (x/k, R y), with x in
the dilated base and y in the unit cell.

`Transform` proves reconstruction for arbitrary L² data. `Horizontal` and
`Testing` give the base energy bound and vertical coefficient identity for
elements of the closed Dirichlet graph. `Energy` then reconstructs each
vertical derivative in L². The bounded operator in `Operator` differentiates
the trial times a conjugate output mode in the vertical directions.
`Column` computes its value on each input mode. The resulting series
converges in the real pair of vertical fields used by `Product.testGraph`.
-/

@[expose] public noncomputable section
open MeasureTheory Set Filter
open scoped InnerProductSpace ComplexConjugate Topology ContDiff ENNReal
namespace Packing.TensorModes
open Packing.Product
variable {n r : ℕ}

attribute [local instance] torVol torProb

variable (P : Drum n r)

/-- An isometric trial family of the counted dimension. The closed
Dirichlet graph supplies gradients satisfying the Rayleigh bound. -/
structure Counted where
  functions : Trials P.q →ₗᵢ[ℂ] H P
  form : ∀ v, ∃ g : G P, (functions v,g) ∈ Shell.graph P.F (rect P) ∧
    ‖g‖^2 ≤ P.k^2 * ‖functions v‖^2

theorem counted_exists : Nonempty (Counted P) := by
  have hd : 2 ≤ n+r := P.hr.trans (Nat.le_add_left _ _)
  have hb := (rect_bound P).subset (sub_rect P)
  obtain ⟨f,g,hf,hg,he⟩ := Shell.mode_family hd P.hF hb (sub_rect P) (P.k^2)
  refine ⟨Shell.combine f hf, fun v => ⟨∑ i, v i • g i, ?_, ?_⟩⟩
  · have h : (∑ i, v i • f i, ∑ i, v i • g i) = ∑ i, v i • (f i,g i) := by
      apply Prod.ext <;> simp [Prod.fst_sum,Prod.snd_sum]
    change (∑ i, v i • f i, ∑ i, v i • g i) ∈ Shell.graph P.F (rect P)
    rw [h]
    exact Submodule.sum_mem _ (fun i _ => (Shell.graph P.F (rect P)).smul_mem (v i) (hg i))
  erw [Shell.sum_energy he v,LinearIsometry.norm_map, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (Shell.counted hd P.hF hb i) (sq_nonneg _)

def expansion (A : Counted P) (θ : Torus r) : Expansion P.q (P.energy θ) where
  wave v := wave P θ (A.functions v)
  coeff a := (innerₛₗ ℂ (basis P θ a)).comp A.functions.toLinearMap
  coeff_eq v i := coeff_eq P θ (A.functions v) i
  base v := by simpa only [LinearIsometry.norm_map] using wave_mass P θ (A.functions v)
  energy v := by
    obtain ⟨g,hg,he⟩ := A.form v
    rw [← A.functions.norm_map v]
    exact energy_sum P θ hg he

def convergence (A : Counted P) (θ : Torus r) (a : Mode r) :
    FormConvergence P P.phi θ a (expansion P A θ) where
  col := column P θ a
  shape := shape P θ a
  limit v := by
    obtain ⟨g,hg,_⟩ := A.form v
    exact ⟨_,(graph_properties P θ a hg).1,column_sum P θ a hg⟩

/-- The spectral expansion and form-domain step of the packing paper, version 1 §5. -/
theorem productResolution : Packing.Product.ProductResolution := by
  intro n r P
  obtain ⟨A⟩ := counted_exists P
  exact ⟨expansion P A, fun θ a => ⟨convergence P A θ a⟩⟩

end Packing.TensorModes
