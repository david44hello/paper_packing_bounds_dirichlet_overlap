-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Compare the Sobolev max-min with smooth test eigenvalues, counts and Riesz sums.
module
public import HeatDomain.Riesz
public import HeatDomain.SobolevTests
public import PaperLib.Analysis.Spectral.DirichletMaxMin.FiniteMeasure
public import PaperLib.Analysis.Spectral.DirichletMaxMin.Counting

@[expose] public noncomputable section
open Bundle Bornology Filter MeasureTheory TopologicalSpace TauCeti TauCeti.Manifold
open PaperLib.RiemannianGeometry
open scoped Manifold ContDiff InnerProductSpace RealInnerProductSpace Topology ENNReal
namespace HeatDomain
variable {d : ℕ} {U V : Set (Space d)} {x y z : Space d} {s t : ℝ}

open TauCeti.PDE
variable {Ω : Opens (Space d)}

theorem variational_eq (hd : 1 ≤ d) (hne : (Ω : Set (Space d)).Nonempty)
    (hv : volume (Ω : Set (Space d)) ≠ ⊤) (k : ℕ) :
    dirichletVariationalEigenvalue Ω (k+1) = eigenvalue (Ω : Set (Space d)) k := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨b,u,hb,he,_⟩ := exists_hilbertBasis_dirichletVariationalEigenvalue (Omega := Ω) hne hv
  let eig := fun n => dirichletVariationalEigenvalue Ω (n+1)
  let J : W1p0 volume Ω 2 →L[ℝ] Lp ℝ 2 (volume.restrict (Ω : Set (Space d))) := W1p0.valueL
  let G : W1p0 volume Ω 2 →L[ℝ] Lp (Space d) 2 (volume.restrict (Ω : Set (Space d))) :=
    W1p.gradient.comp (w1p0Submodule volume Ω 2).toSubmodule.subtypeL
  let B : W1p0 volume Ω 2 →L[ℝ] W1p0 volume Ω 2 →L[ℝ] ℝ := (innerSL ℝ).bilinearComp G G
  have hB (v w) : B v w = dirichletBilin v w := (dirichletBilin_def v w).symm
  have hm : Monotone eig := fun _ _ h =>
    dirichletVariationalEigenvalue_mono hne (Nat.add_le_add_right h 1)
  have hj (n) : J (u n) = b n := (W1p0.valueL_apply _).trans (hb n)
  have hweak (n v) : B (u n) v = eig n * ⟪b n, J v⟫_ℝ := by
    rw [hB, he, dirichletL2Inner_def, hb n]
    simp only [J, W1p0.valueL_apply, eig]
  have hsym (v w) : B v w = B w v := by rw [hB, hB, dirichletBilin_comm]
  have hnon (v) : 0 ≤ B v v := by rw [hB, dirichletBilin_self, dirichletEnergy_def]; positivity
  let D : testFunctions (Ω : Set (Space d)) →ₗ[ℝ] W1p0 volume Ω 2 := embedTestsW Ω.isOpen 2
  have hmass (v : testFunctions (Ω : Set (Space d))) : mass v.val = ‖J (D v)‖ ^ 2 := mass_embedTestsW_valueL Ω.isOpen v
  have henergy (v : testFunctions (Ω : Set (Space d))) : energy v.val = B (D v) (D v) := by
    rw [hB, dirichletBilin_self, dirichletEnergy_def]
    exact energy_embedTestsW Ω.isOpen v
  exact (identify_core D (embedTestsW_dense Ω.isOpen 2) J B hsym hnon
    hmass henergy b eig u hm hj hweak k).2.symm

theorem counting_eq (hd : 1 ≤ d) (hne : (Ω : Set (Space d)).Nonempty)
    (hv : volume (Ω : Set (Space d)) ≠ ⊤) (E : ℝ) :
    dirichletCountingLe Ω E = count (Ω : Set (Space d)) E := by
  rw [dirichletCountingLe_def, count, ite_eq_right hne.ne_empty]
  have hi : {k | 1 ≤ k ∧ dirichletVariationalEigenvalue Ω k ≤ E} =
      Nat.succ '' {k | eigenvalue (Ω : Set (Space d)) k ≤ E} := by
    ext k
    cases k with
    | zero => simp
    | succ n => simp [variational_eq hd hne hv n]
  rw [hi, Set.ncard_image_of_injective _ Nat.succ_injective]

/-- The strict one-indexed first Riesz sum, in the convention of the
improved Berezin–Li–Yau inequality, equals the first smooth-core Riesz mean. -/
theorem first_riesz_eq (hd : 1 ≤ d) (hne : (Ω : Set (Space d)).Nonempty)
    (hv : volume (Ω : Set (Space d)) ≠ ⊤) (E : ℝ) :
    (∑' k : ℕ, if 1 ≤ k ∧ dirichletVariationalEigenvalue Ω k < E then
      E - dirichletVariationalEigenvalue Ω k else 0) = rieszMean 1 (Ω : Set (Space d)) E := by
  let f : ℕ → ℝ := fun k => if 1 ≤ k ∧ dirichletVariationalEigenvalue Ω k < E then
    E - dirichletVariationalEigenvalue Ω k else 0
  have hs : Function.support f ⊆ Set.range Nat.succ := by
    rintro (_|k) hk
    · simp [Function.mem_support, f] at hk
    exact ⟨k, rfl⟩
  rw [← Nat.succ_injective.tsum_eq hs, rieszMean, ite_eq_right hne.ne_empty]
  refine tsum_congr fun n => ?_
  have hp : 1 ≤ n+1 := by omega
  simp only [f, Nat.succ_eq_add_one, variational_eq hd hne hv, hp, true_and, Real.rpow_one]
  split
  · next h => exact (max_eq_left (sub_nonneg.mpr h.le)).symm
  · next h => exact (max_eq_right (sub_nonpos.mpr (le_of_not_gt h))).symm

end HeatDomain
