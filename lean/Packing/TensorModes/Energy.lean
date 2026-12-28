-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.20 - Combine the energy bounds and reconstruct vertical derivatives in the physical L2 space.
module
public import Packing.Core
public import Packing.TensorModes.Testing

@[expose] public noncomputable section
open MeasureTheory Set Filter
open scoped InnerProductSpace ComplexConjugate Topology ContDiff ENNReal
namespace Packing.TensorModes
open Packing.Product
variable {n r : ℕ}

attribute [local instance] torVol torProb

variable (P : Drum n r)

theorem rate_sq (θ : Torus r) (a : Mode r) (c : ℂ) :
    (∑ j, ‖rate P θ a j * c‖^2) = P.k^2 * (‖P.momentum θ a.2‖^2 * ‖c‖^2) := by
  rw [EuclideanSpace.norm_sq_eq,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp [rate,mul_pow,Real.norm_eq_abs,mul_assoc]

theorem vertical_bound (θ : Torus r) {f : H P} {g : G P}
    (h : (f,g) ∈ Shell.graph P.F (rect P)) (s : Finset (Mode r)) :
    P.k^2 * (∑ a ∈ s, ‖P.momentum θ a.2‖^2 * ‖⟪basis P θ a,f⟫_ℂ‖^2) ≤
      ∑ j : Fin r, ‖component P (Fin.natAdd n j) g‖^2 := by
  rw [Finset.mul_sum]
  simp_rw [← rate_sq P θ]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro j _
  have hs := (basis_orth P θ).sum_inner_products_le (s := s)
    (component P (Fin.natAdd n j) g)
  refine le_trans ?_ hs
  exact Finset.sum_le_sum fun a _ => by rw [(graph_properties P θ a h).2 j]

theorem form_bound (θ : Torus r) {f : H P} {g : G P}
    (h : (f,g) ∈ Shell.graph P.F (rect P)) (s : Finset (Mode r)) :
    P.k^2 * (∑ a ∈ s, P.energy θ a * ‖⟪basis P θ a,f⟫_ℂ‖^2) ≤ ‖g‖^2 := by
  simp only [Drum.energy,add_mul,Finset.sum_add_distrib,mul_add]
  exact (add_le_add (horizontal P θ h s) (vertical_bound P θ h s)).trans_eq (split_grad P g)

theorem energy_sum (θ : Torus r) {f : H P} {g : G P}
    (h : (f,g) ∈ Shell.graph P.F (rect P)) (he : ‖g‖^2 ≤ P.k^2 * ‖f‖^2) :
    ∃ a : ℝ, a ≤ ‖f‖^2 ∧
      HasSum (fun b => P.energy θ b * ‖⟪basis P θ b,f⟫_ℂ‖^2) a := by
  let w := fun b => P.energy θ b * ‖⟪basis P θ b,f⟫_ℂ‖^2
  have hn : 0 ≤ w := fun b =>
    mul_nonneg (add_nonneg (eig_nn P b.1) (sq_nonneg _)) (sq_nonneg _)
  have hi (s : Finset (Mode r)) : ∑ b ∈ s, w b ≤ ‖f‖^2 :=
    le_of_mul_le_mul_left ((form_bound P θ h s).trans he) (pow_pos P.hk _)
  have hs := summable_of_sum_le hn hi
  exact ⟨_,le_of_tendsto hs.hasSum (Eventually.of_forall hi),hs.hasSum⟩

theorem raw_sum (θ : Torus r) {f : H P} {g : G P}
    (h : (f,g) ∈ Shell.graph P.F (rect P)) :
    HasSum (fun b => ⟪basis P θ b,f⟫_ℂ • jet P θ b) (raw P f g) := by
  have hv : HasSum (fun b => ⟪basis P θ b,f⟫_ℂ • (jet P θ b).2) (raw P f g).2 := by
    apply Pi.hasSum.mpr
    intro j
    refine (reconstruct P θ (component P (Fin.natAdd n j) g)).congr_fun fun b => ?_
    rw [(graph_properties P θ b h).2 j]
    change ⟪basis P θ b,f⟫_ℂ • (rate P θ b j • basis P θ b) = _
    rw [smul_smul,mul_comm ⟪basis P θ b,f⟫_ℂ]
  exact (reconstruct P θ f).prodMk hv

theorem column_sum (θ : Torus r) (a : Mode r) {f : H P} {g : G P}
    (h : (f,g) ∈ Shell.graph P.F (rect P)) :
    HasSum (fun b => pairScale ⟪basis P θ b,f⟫_ℂ (pair P (action P θ a (jet P θ b))))
      (pair P (action P θ a (raw P f g))) := by
  have hs := (raw_sum P θ h).mapL (action P θ a)
  exact (hs.map (pair P) (pair_cont P)).congr_fun fun b => by
    rw [Function.comp_apply,map_smul,pair_smul]

end Packing.TensorModes
