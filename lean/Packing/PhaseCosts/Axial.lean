-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Packing.Core
public import Packing.PhaseCosts.Transfer
public import Packing.PhaseCosts.Split

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
namespace Packing.PhaseCosts
open Classical Stability Stability.Radial Stability.Fourier Stability.Diagonal
variable {d : ℕ} {R τ M l : ℝ} {κ : Cutoffs} {f U : X d → ℝ}

abbrev Modeset (d : ℕ) := Finset (Stability.Lattice (d+1))

def pulse (R : ℝ) (p : Stability.Lattice (d+1)) (t : ℝ) :=
  Complex.exp ((Complex.I * (wave R p 0 : ℂ)) * t)

def velocity (R : ℝ) (p : Stability.Lattice (d+1)) (t : ℝ) :=
  pulse R p t * (Complex.I * (wave R p 0 : ℂ))

theorem pulse_end (hr : 0 < R) (p : Stability.Lattice (d+1)) :
    pulse R p R = 1 := by
  have he : (wave R p 0 : ℂ) * R = 2 * Real.pi * (p 0 : ℂ) := by
    change ((2 * Real.pi / R * (p 0 : ℝ) : ℝ) : ℂ) * R = _
    push_cast
    field_simp
  rw [pulse,mul_assoc,he,show Complex.I * (2 * Real.pi * (p 0 : ℂ)) =
    (p 0 : ℂ) * (2 * Real.pi * Complex.I) by ring,Complex.exp_int_mul_two_pi_mul_I]

theorem pulse_deriv (R : ℝ) (p : Stability.Lattice (d+1)) (t : ℝ) :
    HasDerivAt (pulse R p) (velocity R p t) t := by
  have h : HasDerivAt (fun t : ℝ => (t:ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
  simpa [pulse,velocity] using!
    (h.const_mul (Complex.I * (wave R p 0 : ℂ))).cexp

def lineMap (S : Finset (Stability.Lattice d)) (T : Modeset d)
    (q : Stability.Lattice (d+1) → ℝ → ℂ) : Coeff d →ₗ[ℂ] (ℝ → S → ℂ) :=
  LinearMap.pi fun t => LinearMap.pi fun i =>
    ∑ p ∈ T.filter (fun p => tailMode p = i.val), q p t • LinearMap.proj p

theorem lineMap_apply (S : Finset (Stability.Lattice d)) (T : Modeset d)
    (q : Stability.Lattice (d+1) → ℝ → ℂ) (x : Coeff d) (t : ℝ) (i : S) :
    lineMap S T q x t i =
      ∑ p ∈ T.filter (fun p => tailMode p = i.val), q p t * x p := by
  simp [lineMap,LinearMap.sum_apply]

variable {E : Type} [AddCommGroup E] [Module ℂ E]

def axialPath (D : Disk d R τ) (T : Modeset d) (hr : 0 < R)
    (x : E →ₗ[ℂ] Coeff d) (hz : ∀ v, atZero D.S T (x v) = 0) :
    Paths D.S E R where
  z := (lineMap D.S T (pulse R)).comp x
  dz := (lineMap D.S T (velocity R)).comp x
  deriv v t i := by
    simp only [LinearMap.comp_apply,lineMap_apply]
    exact HasDerivAt.fun_sum fun p _ => (pulse_deriv R p t).mul_const _
  cont v i := by
    simp only [LinearMap.comp_apply,lineMap_apply,velocity,pulse]
    fun_prop
  left v := by
    ext i
    simpa [lineMap_apply,pulse,atZero,LinearMap.sum_apply] using congrFun (hz v) i
  right v := by
    ext i
    simpa [lineMap_apply,pulse_end hr,atZero,LinearMap.sum_apply] using congrFun (hz v) i

/-- Reduction of the remaining torus approximation step to finite data. -/
def StepApproximation (d : ℕ) (κ : Cutoffs) : Prop :=
  ∀ {R τ M l : ℝ} (hr : 1 ≤ R), R⁻¹ ≤ τ → τ < 1/4 → 0 < M → l ∈ Ioo (0:ℝ) (1/8) →
  ∀ (D : Disk d R τ) (T : Modeset d), (∀ p ∈ T, tailMode p ∈ D.S) →
  ∀ f U : X (d+1) → ℝ, Potential (cube (d+1) R) f 1 → Potential (cube (d+1) R) U M →
  ∀ (E : Type) [AddCommGroup E] [Module ℂ E] [Module.Finite ℂ E] (x : E →ₗ[ℂ] Coeff d)
    (hz : ∀ v, atZero D.S T (x v) = 0),
    (∀ v, v ≠ 0 → inside κ R l f U T (x v) < 0) →
    ∃ s : Steps D.S D.b (D.p κ) R (R * Stability.average R f) (R * Stability.average R U)
      (variation κ * (R * Stability.average R f)),
      ∀ v, v ≠ 0 → stepForm (axialPath D T (zero_lt_one.trans_le hr) x hz)
        s.h s.n (stepSquare D.b l s.W s.U) v < 0

theorem cut_of_steps (ht : HermitianTransfer) (hs : StepApproximation d κ) : CutEstimate d κ := by
  intro R τ M l hr hτ htau hm hl D T hT f U hf hu E _ _ _ x hz hn
  obtain ⟨s,h⟩ := hs hr hτ htau hm hl D T hT f U hf hu E x hz hn
  have hp := (inv_pos.mpr (zero_lt_one.trans_le hr)).trans_le hτ
  have hh := step_bound ht (D.b_pos hp) D.b_le (D.b_active hp κ) hl
    (axialPath D T (zero_lt_one.trans_le hr) x hz) s h
  exact hh.trans_eq (by unfold cutBudget; ring)

end Packing.PhaseCosts
