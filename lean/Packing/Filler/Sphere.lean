-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Reduce Taylor rows on the sphere to at most two powers in the distinguished coordinate.
module
public import Packing.Core
public import Packing.Filler.Width

@[expose] public noncomputable section
open MeasureTheory Set
namespace Packing.Filler

namespace Sphere

/-- A separate coordinate records the sphere relation. Real directions embed
by scalar extension. No norm constraint is needed beyond this identity. -/
def S (n : ℕ) := {x : ℂ × (Fin n → ℂ) // x.1 ^ 2 + (∑ i, x.2 i ^ 2) = 1}

variable {n K : ℕ}

def z : S n → ℂ := fun x => x.val.1
def p (i : Fin n) : S n → ℂ := fun x => x.val.2 i

theorem relation : (z (n := n)) ^ 2 = 1 - ∑ i : Fin n, p i ^ 2 := by
  ext x
  simpa [z, p, Finset.sum_apply, eq_sub_iff_add_eq] using x.property

def mon (e : Fin n → ℕ) : S n → ℂ := ∏ i, p i ^ e i

def inc (e : Fin n → ℕ) (i : Fin n) (k : ℕ) := fun j => e j + if i = j then k else 0

theorem mon_inc (e : Fin n → ℕ) (i : Fin n) (k : ℕ) :
    mon (inc e i k) = mon e * p i ^ k := by
  unfold mon inc
  simp only [pow_add, Finset.prod_mul_distrib]
  congr 1
  have h (j : Fin n) : p j ^ (if i = j then k else 0) =
      if i = j then p j ^ k else 1 := by split <;> simp
  simp_rw [h]
  simp

theorem inc_sum (e : Fin n → ℕ) (i : Fin n) (k : ℕ) :
    ∑ j, inc e i k j = (∑ j, e j) + k := by
  simp [inc, Finset.sum_add_distrib]

def generators (n K : ℕ) (a : Fin 2 × (Fin n → Fin K)) : S n → ℂ :=
  z ^ a.1.val * mon (fun i => (a.2 i).val)

def reduced (n K : ℕ) := Submodule.span ℂ (Set.range (generators n K))

instance (n K : ℕ) : Module.Finite ℂ (reduced n K) :=
  Module.Finite.span_of_finite ℂ (Set.finite_range _)

theorem rank (n K : ℕ) : Module.finrank ℂ (reduced n K) ≤ 2 * K ^ n := by
  refine (finrank_range_le_card (R := ℂ) (generators n K)).trans ?_
  simp

theorem mon_mem (j : ℕ) (e : Fin n → ℕ) (h : j + (∑ i, e i) < K) :
    z ^ j * mon e ∈ reduced n K := by
  induction j using Nat.strong_induction_on generalizing e with
  | ind j ih =>
    by_cases hj : j < 2
    · have he (i : Fin n) : e i < K := by
        have hh : e i ≤ ∑ l, e l := Finset.single_le_sum (f := e)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        omega
      exact Submodule.subset_span (Set.mem_range.mpr
        ⟨(⟨j, hj⟩, fun i => ⟨e i, he i⟩), rfl⟩)
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 2 := ⟨j - 2, by omega⟩
    rw [pow_add, relation, mul_sub, mul_one, sub_mul, Finset.mul_sum, Finset.sum_mul]
    refine (reduced n K).sub_mem (ih k (by omega) e (by omega)) ?_
    apply Submodule.sum_mem
    intro i _
    have hh := ih k (by omega) (inc e i 2) (by rw [inc_sum]; omega)
    rw [mon_inc, ← mul_assoc, mul_right_comm] at hh
    exact hh

def linear (a : ℂ) (v : Fin n → ℂ) : S n → ℂ := a • z + ∑ i, v i • p i

private theorem power_mem (a : ℂ) (v : Fin n → ℂ) (m j : ℕ) (e : Fin n → ℕ)
    (h : m + j + (∑ i, e i) < K) :
    linear a v ^ m * (z ^ j * mon e) ∈ reduced n K := by
  induction m generalizing j e with
  | zero => simpa using mon_mem j e (K := K) (by omega)
  | succ m ih =>
    rw [pow_succ, show linear a v = a • z + ∑ i, v i • p i from rfl,
      mul_add, add_mul, Finset.mul_sum, Finset.sum_mul]
    apply Submodule.add_mem
    · rw [mul_smul_comm, smul_mul_assoc, mul_assoc, ← mul_assoc (z (n := n)), ← pow_succ']
      exact Submodule.smul_mem _ _ (ih (j + 1) e (by omega))
    · apply Submodule.sum_mem
      intro i _
      rw [mul_smul_comm, smul_mul_assoc]
      apply Submodule.smul_mem
      have hh := ih j (inc e i 1) (by rw [inc_sum]; omega)
      rw [mon_inc, pow_one] at hh
      convert hh using 1
      unfold linear
      ring

/-- All Taylor rows, as the spatial argument varies, lie in one fixed
finite dimensional space of dimension at most 2 K^n, with n = d - 1. -/
theorem taylor_mem (a : ℂ) (v : Fin n → ℂ) (K : ℕ) :
    (fun x => taylor K (linear a v x)) ∈ reduced n K := by
  have he : (fun x => taylor K (linear a v x)) =
      ∑ m ∈ Finset.range K, ((m.factorial : ℂ)⁻¹) • (linear a v ^ m) := by
    ext x
    simp [taylor, Finset.sum_apply, div_eq_inv_mul]
  rw [he]
  apply Submodule.sum_mem
  intro m hm
  apply Submodule.smul_mem
  have hh := power_mem (K := K) a v m 0 (fun _ => 0) (by simpa using Finset.mem_range.mp hm)
  simpa [mon] using hh

end Sphere

end Packing.Filler
