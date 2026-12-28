-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Remove the free modes and lifted spherical Taylor moments on all copies.
module
public import Packing.Core
public import Packing.LowerTrials.Bands

@[expose] public noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace Packing.LowerTrials
open Filler
variable {d n K J a : ℕ} {R t γ b A C : ℝ} {Z : Cell d}

open Module
variable {I F : Finset (Lattice d)}

def direction (ξ : X d) := ‖ξ‖⁻¹ • ξ
def angle (ξ y : X d) : ℝ := ⟪direction ξ, y⟫_ℝ
def phase (ξ y : X d) : ℂ := wave ⟪ξ, y⟫_ℝ

theorem norm_direction {ξ : X d} (h : ξ ≠ 0) : ‖direction ξ‖ = 1 := by
  rw [direction, norm_smul, Real.norm_of_nonneg (by positivity),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

theorem norm_phase (ξ y : X d) : ‖phase ξ y‖ = 1 := by
  simp [phase, wave, Complex.norm_exp]

theorem center_phase {ξ : X d} (h : ξ ≠ 0) (x c : X d) :
    phase ξ c * wave (‖ξ‖ * angle ξ (x-c)) = phase ξ x := by
  have he : ‖ξ‖ • direction ξ = ξ := smul_inv_smul₀ (norm_ne_zero_iff.mpr h) _
  unfold phase wave angle
  rw [← real_inner_smul_left, he, inner_sub_right, ← Complex.exp_add, ← mul_add,
    ← Complex.ofReal_add, add_sub_cancel]

theorem mid.nonzero (h : mid R t C I) (ht : t < 1 / 32) (i : Fin I.card) :
    frequency R (index I i) ≠ 0 := by
  have hh := ((h _).mp (index_mem I i)).1
  intro hz
  rw [excess, hz, norm_zero] at hh
  linarith

/-- Lift each nonzero lattice direction to the complex sphere. This also
identifies the polynomial at every displacement, with its imaginary unit. -/
theorem lift_directions (hd : 1 ≤ d) (ξ : Fin J → X d) (hn : ∀ i, ξ i ≠ 0)
    (V : Submodule ℂ (Sphere.S (d-1) → ℂ))
    (hp : ∀ (a : ℂ) (v : Fin (d-1) → ℂ), (fun x => taylor K (Sphere.linear a v x)) ∈ V) :
    ∃ θ : Fin J → Sphere.S (d-1), ∀ y : X d, ∃ g : V, ∀ i,
      g.val (θ i) = taylor K (Complex.I * angle (ξ i) y) := by
  cases d with
  | zero => omega
  | succ n =>
    let f := fun i => direction (ξ i)
    have hs (i) : ((f i 0 : ℝ) : ℂ)^2 +
        (∑ j : Fin n, ((f i j.succ : ℝ) : ℂ)^2) = 1 := by
      have he := EuclideanSpace.real_norm_sq_eq (f i)
      rw [show ‖f i‖ = 1 from norm_direction (hn i), one_pow, Fin.sum_univ_succ] at he
      exact_mod_cast he.symm
    let θ : Fin J → Sphere.S n := fun i =>
      ⟨((f i 0 : ℂ), fun j => (f i j.succ : ℂ)), hs i⟩
    refine ⟨θ, fun y => ⟨⟨_, hp (Complex.I * y 0) (fun j => Complex.I * y j.succ)⟩, ?_⟩⟩
    intro i
    apply congrArg (taylor K)
    change Sphere.linear (Complex.I * y 0) (fun j : Fin n => Complex.I * y j.succ) (θ i) = _
    have happ (g : Fin n → Sphere.S n → ℂ) (x : Sphere.S n) :
        (∑ j, g j) x = ∑ j, g j x := Finset.sum_apply _ _ _
    change Complex.I * (y 0 : ℂ) * (f i 0 : ℂ) +
      (∑ j : Fin n, (Complex.I * (y j.succ : ℂ)) • Sphere.p j) (θ i) = _
    rw [happ]
    change Complex.I * (y 0 : ℂ) * (f i 0 : ℂ) +
      (∑ j : Fin n, Complex.I * (y j.succ : ℂ) * (f i j.succ : ℂ)) = _
    simp only [f, angle, PiLp.inner_apply, Real.inner_apply,
      Fin.sum_univ_succ, Complex.ofReal_add, Complex.ofReal_sum, Complex.ofReal_mul,
      mul_add, Finset.mul_sum, mul_assoc]
    simp only [mul_comm]

def moment (R : ℝ) (I : Finset (Lattice d)) (θ : Fin I.card → Sphere.S (d-1))
    {V : Submodule ℂ (Sphere.S (d-1) → ℂ)} (c : X d) (u : Coeff d) : V →ₗ[ℂ] ℂ where
  toFun g := ∑ i, u (index I i) * phase (frequency R (index I i)) c * g.val (θ i)
  map_add' g f := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' a g := by simp [Finset.mul_sum, mul_left_comm]

/-- The target has one scalar per basis function, box, and copy. -/
def remove (R : ℝ) (F I : Finset (Lattice d)) (θ : Fin I.card → Sphere.S (d-1))
    (V : Submodule ℂ (Sphere.S (d-1) → ℂ)) [Module.Finite ℂ V]
    (c : Fin n → Fin a → X d) (U : (Fin J → ℂ) →ₗ[ℂ] Coeff d) :
    Constraints n a (finrank ℂ V) where
  free := F.card
  trialDim := J
  map := {
    toFun := fun y => (fun i => U y (index F i), fun l k j =>
      moment R I θ (c l k) (U y) (finBasis ℂ V j))
    map_add' := by
      intro x y
      ext <;> simp [moment, add_mul, Finset.sum_add_distrib]
    map_smul' := by
      intro z y
      ext <;> simp [moment, Finset.mul_sum, mul_assoc] }

variable {V : Submodule ℂ (Sphere.S (d-1) → ℂ)} [Module.Finite ℂ V]
  {c : Fin n → Fin a → X d} {U : (Fin J → ℂ) →ₗ[ℂ] Coeff d}
  {θ : Fin I.card → Sphere.S (d-1)} {y : Fin J → ℂ}

theorem free_zero (hy : (remove R F I θ V c U).map y = 0)
    (hF : ∀ p, p ∈ F ↔ ‖frequency R p‖ ^ 2 ≤ 1-t) :
    ∀ p, U y p ≠ 0 → -t < excess R p := by
  intro p hp
  by_contra! h
  obtain ⟨i,rfl⟩ := index_exists ((hF p).mpr (by unfold excess at h; linarith))
  exact hp (congrFun (congrArg Prod.fst hy) i)

theorem taylor_zero (hy : (remove R F I θ V c U).map y = 0)
    (hθ : ∀ z : X d, ∃ g : V, ∀ i, g.val (θ i) =
      taylor K (Complex.I * angle (frequency R (index I i)) z))
    (l : Fin n) (k : Fin a) (z : X d) :
    ∑ i, U y (index I i) * phase (frequency R (index I i)) (c l k) *
      taylor K (Complex.I * angle (frequency R (index I i)) z) = 0 := by
  have he : moment (V := V) R I θ (c l k) (U y) = 0 := by
    apply (finBasis ℂ V).ext
    intro i
    exact congrFun (congrFun (congrFun (congrArg Prod.snd hy) l) k) i
  obtain ⟨g,hg⟩ := hθ z
  simp_rw [← hg]
  exact LinearMap.congr_fun he g

end Packing.LowerTrials
