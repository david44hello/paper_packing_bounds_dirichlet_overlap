-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Orthonormalize the shifted Fourier input and recover physical unit norm.
module
public import Packing.Core
public import Packing.LowerTrials.Bands

@[expose] public noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace Packing.LowerTrials
open Filler
variable {d n K J a : ℕ} {R t γ b A C : ℝ} {Z : Cell d}

variable {Y : Type} [AddCommGroup Y] [Module ℂ Y] [Module.Finite ℂ Y]

def FiniteEnergy (R : ℝ) (u : Coeff d) :=
  Summable (fun p => ‖frequency R p‖ ^ 2 * ‖u p‖ ^ 2)

def retained (R t : ℝ) (u : Coeff d) := ∀ p, u p ≠ 0 → -t < excess R p

theorem shift_pos (hg : 0 < γ) (ht : 0 < t) {p : Lattice d} (hp : -t < excess R p) :
    0 < shiftM R γ t p := by unfold shiftM; nlinarith

def weight (R γ t : ℝ) (u : Coeff d) (p : Lattice d) : ℂ :=
  (Real.sqrt (shiftM R γ t p) : ℂ) * u p

theorem weight_mem (hg : 0 < γ) (ht : 0 < t) {u : Coeff d} (he : FiniteEnergy R u)
    (hr : retained R t u) : Memℓp (weight R γ t u) 2 := by
  have h := he.add ((parseval u).summable.mul_left (-1 + (1 + γ / 4) * t))
  have hs : Summable (fun p => ‖weight R γ t u p‖ ^ 2) := by
    refine h.congr fun p => ?_
    simp only [weight, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    by_cases hu : u p = 0
    · simp [hu]
    rw [Real.sq_sqrt (shift_pos hg ht (hr p hu)).le, shiftM, excess]
    ring
  exact memℓp_gen (by simpa using hs)

theorem weighted_basis (hg : 0 < γ) (ht : 0 < t)
    (U : Y →ₗ[ℂ] Coeff d) (hi : Function.Injective U)
    (he : ∀ y, FiniteEnergy R (U y)) (hr : ∀ y, retained R t (U y)) :
    ∃ (x : Fin (Module.finrank ℂ Y) → Y) (w : Fin (Module.finrank ℂ Y) → Coeff d),
      Orthonormal ℂ w ∧ ∀ j p, w j p = weight R γ t (U (x j)) p := by
  let T : Y →ₗ[ℂ] Coeff d := {
    toFun := fun x => ⟨weight R γ t (U x), weight_mem hg ht (he x) (hr x)⟩
    map_add' := by
      intro x y
      apply lp.ext
      funext p
      change weight R γ t (U (x+y)) p = weight R γ t (U x) p + weight R γ t (U y) p
      simp [weight, mul_add]
    map_smul' := by
      intro c x
      apply lp.ext
      funext p
      change weight R γ t (U (c • x)) p = c * weight R γ t (U x) p
      simp [weight, mul_left_comm] }
  have hT : Function.Injective T := by
    apply (injective_iff_map_eq_zero T).mpr
    intro y hy
    apply hi
    rw [map_zero]
    apply lp.ext
    funext p
    change U y p = 0
    by_contra hp
    have h0 : weight R γ t (U y) p = 0 :=
      congrArg (fun f : Coeff d => f p) hy
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr
      (Real.sqrt_pos.mpr (shift_pos hg ht (hr y p hp))).ne') hp h0
  suffices ∃ (x : Fin (Module.finrank ℂ (LinearMap.range T)) → Y)
      (w : Fin (Module.finrank ℂ (LinearMap.range T)) → Coeff d),
      Orthonormal ℂ w ∧ ∀ j p, w j p = weight R γ t (U (x j)) p by
    rwa [LinearMap.finrank_range_of_inj hT] at this
  let B := stdOrthonormalBasis ℂ (LinearMap.range T)
  let e := LinearEquiv.ofInjective T hT
  refine ⟨fun j => e.symm (B j), fun j => (B j).val, ?_, fun j p => ?_⟩
  · exact B.orthonormal.comp_linearIsometry (LinearMap.range T).subtypeₗᵢ
  · exact congrArg (fun u : LinearMap.range T => u.val p) (e.apply_symm_apply (B j)).symm

structure Normalized (R γ t : ℝ) (u w : Coeff d) (μ : ℝ) : Prop where
  unit : ‖u‖ = 1
  pos : 0 < μ
  keep : retained R t u
  scale : ∀ p, weight R γ t u p = (Real.sqrt (t * μ) : ℂ) * w p

variable {u w : Coeff d} {μ : ℝ}

omit [Module.Finite ℂ Y] in
theorem normalize (ht : 0 < t) (U : Y →ₗ[ℂ] Coeff d) (hr : ∀ y, retained R t (U y))
    {x : Y} (hw : ‖w‖ = 1) (hx : ∀ p, w p = weight R γ t (U x) p) :
    ∃ y : Y, ∃ μ, Normalized R γ t (U y) w μ := by
  have hn : 0 < ‖U x‖ := by
    apply norm_pos_iff.mpr
    intro hz
    have h0 : w = 0 := by
      apply lp.ext
      funext p
      simp [hx, hz, weight]
    simp [h0] at hw
  let c := ‖U x‖⁻¹
  have hc : 0 < c := by unfold c; positivity
  refine ⟨(c : ℂ) • x, c ^ 2 / t, ?_, by positivity, hr _, fun p => ?_⟩
  · rw [map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg hc.le]
    exact inv_mul_cancel₀ hn.ne'
  · rw [mul_div_cancel₀ _ ht.ne', Real.sqrt_sq hc.le, hx]
    simp [weight, mul_left_comm]

theorem Normalized.weighted (h : Normalized R γ t u w μ) (hg : 0 < γ) (ht : 0 < t)
    (p : Lattice d) : t * μ * ‖w p‖ ^ 2 = shiftM R γ t p * ‖u p‖ ^ 2 := by
  have hp := h.pos
  have he := congrArg (fun z : ℂ => ‖z‖ ^ 2) (h.scale p).symm
  simp only [weight, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (show 0 ≤ t * μ by positivity)] at he
  by_cases hu : u p = 0
  · simpa [hu] using he
  rwa [Real.sq_sqrt (shift_pos hg ht (h.keep p hu)).le] at he

theorem Normalized.phase (h : Normalized R γ t u w μ) (hg : 0 < γ) (ht : 0 < t)
    (p : Lattice d) :
    (Real.sqrt μ : ℂ) * (rootWeight R γ t p : ℂ) * w p = u p := by
  have hp := h.pos
  by_cases hu : -t < excess R p
  · have hm := shift_pos hg ht hu
    have he := h.scale p
    rw [weight, Real.sqrt_mul ht.le, Complex.ofReal_mul] at he
    rw [rootWeight, ite_eq_left hu, Real.sqrt_div ht.le, Complex.ofReal_div]
    have hn : (Real.sqrt (shiftM R γ t p) : ℂ) ≠ 0 := by positivity
    field_simp
    linear_combination -he
  · have hz : u p = 0 := Classical.byContradiction fun hp => hu (h.keep p hp)
    simp [rootWeight, hu, hz]

end Packing.LowerTrials
