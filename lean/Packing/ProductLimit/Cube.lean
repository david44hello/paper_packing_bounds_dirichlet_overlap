-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Identify the ordered cube spectrum with the sine basis of the open box.
module
public import Packing.Core
public import Packing.Base
public import Packing.ProductLimit.Cells
public import HeatDomain.Library

@[expose] public noncomputable section
open MeasureTheory Bornology Filter Set Topology
open scoped ENNReal
namespace Packing.ProductLimit
open Classical

open Real TauCeti TauCeti.PDE

/-- Dirichlet sine spectrum with the indexing convention of the orthant cells.
Use PaperLib's sorted sine Hilbert basis, identify its weak eigenvalues by
max-min, and pass to the smooth test definition through HeatDomain.Library. -/
theorem cube_spectrum {r : ℕ} (hr : 1 ≤ r) (R : ℝ) (hR : 0 < R) :
    ∃ e : ℕ ≃ (Fin r → ℕ), ∀ j, HeatDomain.eigenvalue (cube r R) j =
      (π * ‖corner (e j)‖ / R)^2 := by
  let : NeZero r := ⟨by omega⟩
  let a := fun _ : Fin r => (0 : ℝ)
  let b := fun _ : Fin r => R
  have hab : ∀ i, a i < b i := fun _ => hR
  have hset : (openBox a b : Set (X r)) = cube r R := by rw [coe_openBox]; rfl
  obtain ⟨e,B,hm,ht,hB,_⟩ := exists_openBoxSineHilbertBasis_nat_monotone hab
  choose u hu hu' using fun j : ℕ => exists_w1p0_openBoxSineHilbertBasis hab (e j)
  have h := dirichletVariationalEigenvalue_and_counting_of_hilbertBasis
    (basis := B) (eigvec := u) hm ht (fun j => (hu j).trans (hB j).symm)
    (fun j v => by rw [dirichletBilin_eq_energyFormH1, dirichletL2Inner_def]; exact hu' j v)
  refine ⟨e, fun j => ?_⟩
  rw [← hset, ← HeatDomain.variational_eq (Ω := openBox a b) hr
      (by rw [hset]; exact cube_nonempty r hR)
      (by rw [hset]; exact (cube_bounded r R).measure_lt_top.ne),
    h.1 j, Function.comp_apply, openBoxDirichletEigenvalue_def,
    div_pow, mul_pow, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [a, b, corner, WithLp.ofLp_toLp, Nat.cast_add, Nat.cast_one, sub_zero]
  ring

end Packing.ProductLimit
