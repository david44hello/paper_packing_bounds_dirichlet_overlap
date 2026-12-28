-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Packing.PhaseCosts.RealPaths
public import Packing.PhaseCosts.RelativeBasis

@[expose] public noncomputable section
open MeasureTheory Set
namespace Packing.PhaseCosts
open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
variable {ι : Type} [Fintype ι] [DecidableEq ι]

open Realify

private theorem all_frames {n : ℕ} {B : ℕ → Mat ι} (hb : ∀ j < n, (B j).PosDef) :
    ∃ α : ℕ → ι → ℝ, ∀ j < n - 1, ∃ r : Relative (B j) (B (j+1)), r.α = α j := by
  have h (j : ℕ) : ∃ a : ι → ℝ, j < n-1 → ∃ r : Relative (B j) (B (j+1)), r.α = a := by
    by_cases hj : j < n-1
    · obtain ⟨r⟩ := exists_relative (hb j (by omega)) (hb (j+1) (by omega))
      exact ⟨r.α,fun _ => ⟨r,rfl⟩⟩
    · exact ⟨0,fun hj' => (hj hj').elim⟩
  exact Classical.axiomOfChoice h

private theorem twice_speed {n : ℕ} {B : ℕ → Mat ι} (hb : ∀ j < n, (B j).PosDef)
    (U : ℕ → Mat ι) (h : ℝ) :
    (∑ j ∈ Finset.range n, h * ((blocks (B j)).trace +
      4 * ((blocks (B j))⁻¹ * blocks (U j)).trace)) =
    2 * (∑ j ∈ Finset.range n, h * (tr (B j) + 4 * tr ((B j)⁻¹ * U j))) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [← Realify.inv (hb j (Finset.mem_range.mp hj)), ← Realify.mul,
      Realify.trace,Realify.trace]
  ring

omit [DecidableEq ι] in
private theorem twice_jumps (n : ℕ) (α : ℕ → ι → ℝ) :
    (∑ j ∈ Finset.range (n-1), (∑ i, |Real.log (Sum.elim (α j) (α j) i)|) / 2) =
    2 * (∑ j ∈ Finset.range (n-1), (∑ i, |Real.log (α j i)|) / 2) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]
  ring

/-- Realification preserves strict negativity and doubles each of the index,
speed and junction charges. The constants of the finite transfer are unchanged. -/
theorem hermitian_transfer (input : RealTransfer) : HermitianTransfer := by
  intro ι _ _ E _ _ _ R h n hh hn hr Z B U hb hu hneg
  let _ := Module.compHom E (algebraMap ℝ ℂ)
  let _ : IsScalarTower ℝ ℂ E := IsScalarTower.of_compHom ℝ ℂ E
  let _ : Module.Finite ℝ E := Module.Finite.trans ℂ E
  obtain ⟨α,hα⟩ := all_frames hb
  let β := fun j => Sum.elim (α j) (α j)
  have hz (v : E) (hv : v ≠ 0) :
      rForm (paths Z) h n (fun j => blocks (B j) * blocks (B j) + (4:ℝ) • blocks (U j)) v < 0 := by
    simp only [← Realify.mul, ← Realify.add_smul,forms]
    exact hneg v hv
  have he := input (ι ⊕ ι) E R h n hh hn hr (paths Z) (fun j => blocks (B j))
    (fun j => blocks (U j)) (fun j hj => positive (hb j hj))
    (fun j hj => nonnegative (hu j hj)) hz β
  have hd : Module.finrank ℝ E = 2 * Module.finrank ℂ E := by
    rw [← Module.finrank_mul_finrank ℝ ℂ E,Complex.finrank_real_complex]
  have he' := he (by
    intro j hj
    obtain ⟨r,hr⟩ := hα j hj
    unfold β
    rw [← hr]
    refine ⟨?_,blocks r.Q,?_,?_⟩
    · intro i
      cases i <;> exact r.pos _
    · rw [← Realify.adjoint, ← Realify.mul, ← Realify.mul,r.unitLeft,Realify.one]
    · rw [← Realify.adjoint, ← Realify.mul, ← Realify.mul,r.toRight,Realify.diag])
  refine ⟨fun j => (∑ i, |Real.log (α j i)|) / 2,?_,?_⟩
  · intro j hj
    obtain ⟨r,hr⟩ := hα j hj
    exact ⟨r,by rw [logCost,hr]⟩
  · unfold β at he'
    rw [hd,Nat.cast_mul,Nat.cast_ofNat,twice_speed hb,twice_jumps] at he'
    linarith only [he']

end Packing.PhaseCosts
