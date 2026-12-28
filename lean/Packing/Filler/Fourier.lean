-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Recover the shell and tail estimates from square summable torus coefficients.
module
public import Packing.Core
public import Packing.Filler.Cell

@[expose] public noncomputable section
open MeasureTheory Set
namespace Packing.Filler

open scoped InnerProductSpace lp

abbrev Lattice (d : ℕ) := Fin d → ℤ
abbrev Coeff (d : ℕ) := ℓ²(Lattice d, ℂ)
variable {d J : ℕ} {R γ t : ℝ} {E : Finset (Lattice d)}

def frequency (R : ℝ) (p : Lattice d) : X d :=
  WithLp.toLp 2 (fun i => 2 * Real.pi * (p i : ℝ) / R)

def excess (R : ℝ) (p : Lattice d) := ‖frequency R p‖ ^ 2 - 1
def shiftM (R γ t : ℝ) (p : Lattice d) := excess R p + (1 + γ / 4) * t

def Wide (R γ t : ℝ) (E : Finset (Lattice d)) : Prop :=
  ∀ p, p ∈ E ↔ γ ^ 2 * |excess R p| ≤ 64 * t

/-- Normalized potential outputs in physical L² after imposing the Taylor
conditions. All three include the factor √W / √(tμ). The high-frequency
estimate below uses only multiplication by a bounded potential and Parseval. -/
structure PotentialParts (u : Coeff d) (R t μ pot rad rem : ℝ) where
  bound : ℝ
  bound_nonneg : 0 ≤ bound
  high : Coeff d
  cutoff : ∀ p, high p ≠ 0 → high p = u p ∧ 64 * bound ≤ excess R p
  main : Lp ℂ 2 (volume : Measure (X d))
  first : Lp ℂ 2 (volume : Measure (X d))
  second : Lp ℂ 2 (volume : Measure (X d))
  multiplier : t * μ * ‖main‖ ^ 2 ≤ bound * ‖high‖ ^ 2
  sum : pot = ‖main + first + second‖
  radial : rad = ‖first‖
  remainder : rem = ‖second‖

/-- Fourier form of the direct sum and the two Rayleigh bounds. -/
structure Rayleigh (u f : Coeff d) (R γ t μ pot : ℝ) : Prop where
  energies : ∃ ef eh : ℝ,
    HasSum (fun p => ‖frequency R p‖ ^ 2 * ‖f p‖ ^ 2) ef ∧
    HasSum (fun p => ‖frequency R p‖ ^ 2 * ‖(u - f) p‖ ^ 2) eh ∧
    HasSum (fun p => ‖frequency R p‖ ^ 2 * ‖u p‖ ^ 2) (ef + eh) ∧
    ef ≤ ‖f‖ ^ 2 + t * μ * pot ^ 2 ∧ eh ≤ cutoff γ t * ‖u - f‖ ^ 2

/-- Fourier data for one vector after the free and polynomial conditions.
The u and f entries are unweighted. w is the input weighted by the square
root of M and normalized. tail and shell are the two coordinate truncations. -/
structure Vector (R γ t : ℝ) (E : Finset (Lattice d)) where
  u : Coeff d
  f : Coeff d
  w : Coeff d
  tail : Coeff d
  shell : Coeff d
  μ : ℝ
  pot : ℝ
  rad : ℝ
  rem : ℝ
  positive : 0 < μ
  unit : ‖u‖ = 1
  paired : ⟪f, u⟫_ℂ = ⟪f, f⟫_ℂ
  weighted : ∀ p, t * μ * ‖w p‖ ^ 2 = shiftM R γ t p * ‖u p‖ ^ 2
  retained : ∀ p, u p ≠ 0 → -t < excess R p
  cutoffU : ∀ p, tail p = if p ∈ E then 0 else u p
  cutoffF : ∀ p, shell p = if p ∈ E then f p else 0
  form : Rayleigh u f R γ t μ pot
  parts : PotentialParts u R t μ pot rad rem

def Vector.state (v : Vector R γ t E) : State :=
  ⟨v.μ, ‖v.f‖ ^ 2, ‖v.tail‖, ‖v.shell‖, v.pot, v.rad, v.rem⟩

theorem parseval (u : Coeff d) : HasSum (fun i => ‖u i‖ ^ 2) (‖u‖ ^ 2) := by
  simpa using lp.hasSum_norm (by simp : 0 < (2 : ENNReal).toReal) u

theorem Vector.split (v : Vector R γ t E) (hw : ‖v.w‖ = 1) (ht : 0 < t) :
    v.μ + (1 + γ) * (1 - ‖v.f‖ ^ 2) ≤ v.pot ^ 2 * v.μ + (1 + γ / 4) := by
  obtain ⟨ef, eh, _, _, he, hf, hh⟩ := v.form.energies
  have hmass : ‖v.u - v.f‖ ^ 2 = 1 - ‖v.f‖ ^ 2 := by
    rw [norm_sub_rev, norm_sub_sq (𝕜 := ℂ), v.paired, ← norm_sq_eq_re_inner, v.unit]
    ring
  have heq : ef + eh = t * v.μ * ‖v.w‖ ^ 2 +
      (1 - (1 + γ / 4) * t) * ‖v.u‖ ^ 2 := by
    apply he.unique
    convert (((parseval v.w).mul_left (t * v.μ)).add
      ((parseval v.u).mul_left (1 - (1 + γ / 4) * t))) using 1
    funext p
    simp only [v.weighted, shiftM, excess]
    ring
  rw [v.unit, hw] at heq
  rw [hmass, cutoff] at hh
  apply le_of_mul_le_mul_left _ ht
  linarith only [heq, hf, hh]

theorem Vector.triangle (v : Vector R γ t E) (hw : ‖v.w‖ = 1)
    (ht : 0 < t) (hg : 0 < γ) : v.pot ≤ 1 / 8 + v.rad + v.rem := by
  let q := v.parts
  have hm := v.positive
  have hp (p) : 64 * q.bound * ‖q.high p‖ ^ 2 ≤ t * v.μ * ‖v.w p‖ ^ 2 := by
    by_cases hz : q.high p = 0
    · rw [hz, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero]
      positivity
    obtain ⟨hh, hb⟩ := q.cutoff p hz
    rw [hh, v.weighted]
    exact mul_le_mul_of_nonneg_right (hb.trans (le_add_of_nonneg_right (by positivity))) (sq_nonneg _)
  have hu := hasSum_le hp ((parseval q.high).mul_left (64 * q.bound))
    ((parseval v.w).mul_left (t * v.μ))
  rw [hw] at hu
  have hhi : ‖q.main‖ ≤ 1 / 8 := by
    apply le_of_sq_le_sq _ (by norm_num)
    apply le_of_mul_le_mul_left _ (mul_pos ht hm)
    linarith only [hu, q.multiplier]
  rw [q.sum]
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add hhi q.radial.symm.le)) q.remainder.symm.le)

theorem Vector.tail_le (v : Vector R γ t E) (he : Wide R γ t E) (hw : ‖v.w‖ = 1)
    (ht : 0 < t) (hg : 0 < γ) (hg' : γ < 1 / 4) :
    64 * ‖v.tail‖ ^ 2 ≤ γ ^ 2 * v.μ := by
  have hp := v.positive
  have aux (p : Lattice d) :
      64 * t * ‖v.tail p‖ ^ 2 ≤ γ ^ 2 * (t * v.μ) * ‖v.w p‖ ^ 2 := by
    rw [v.cutoffU]
    split_ifs with h
    · simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
      positivity
    rw [mul_assoc (γ ^ 2), v.weighted, ← mul_assoc]
    by_cases hu : v.u p = 0
    · simp [hu]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    have hx := v.retained p hu
    have hwide := lt_of_not_ge (mt (he p).mpr h)
    have hpos : 0 ≤ excess R p := by
      by_contra! hn
      rw [abs_of_neg hn] at hwide
      have hsmall : γ ^ 2 < 64 := by nlinarith
      have h1 := mul_le_mul_of_nonneg_left (show -excess R p ≤ t by linarith)
        (sq_nonneg γ)
      nlinarith [mul_lt_mul_of_pos_right hsmall ht]
    rw [abs_of_nonneg hpos] at hwide
    exact hwide.le.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity))
      (sq_nonneg _))
  have hh := hasSum_le aux ((parseval v.tail).mul_left (64 * t))
    ((parseval v.w).mul_left (γ ^ 2 * (t * v.μ)))
  rw [hw] at hh
  apply le_of_mul_le_mul_left _ ht
  linarith only [hh]

theorem Vector.mass (v : Vector R γ t E) : ‖v.f‖ ≤ 1 := by
  have h := norm_inner_le_norm (𝕜 := ℂ) v.f v.u
  rw [v.paired, ← inner_self_re_eq_norm, ← norm_sq_eq_re_inner, v.unit] at h
  nlinarith

theorem Vector.pairing (v : Vector R γ t E) : ‖v.f‖ ^ 2 ≤ ‖v.shell‖ + ‖v.tail‖ := by
  have h : ⟪v.f, v.f⟫_ℂ = ⟪v.shell, v.u⟫_ℂ + ⟪v.f, v.tail⟫_ℂ := by
    rw [← v.paired]
    apply (lp.hasSum_inner (𝕜 := ℂ) v.f v.u).unique
    convert ((lp.hasSum_inner (𝕜 := ℂ) v.shell v.u).add
      (lp.hasSum_inner (𝕜 := ℂ) v.f v.tail)) using 1
    ext p
    simp only [v.cutoffF, v.cutoffU]
    split <;> simp
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), inner_self_re_eq_norm, h]
  apply (norm_add_le _ _).trans
  apply add_le_add
  · simpa [v.unit] using norm_inner_le_norm (𝕜 := ℂ) v.shell v.u
  · exact (norm_inner_le_norm (𝕜 := ℂ) _ _).trans (mul_le_of_le_one_left (norm_nonneg _) v.mass)

theorem Vector.valid (v : Vector R γ t E) (he : Wide R γ t E) (hw : ‖v.w‖ = 1)
    (ht : 0 < t) (hg : 0 < γ) (hg' : γ < 1 / 4) : Valid γ v.state :=
  ⟨v.positive, pow_le_one₀ (norm_nonneg _) v.mass, v.split hw ht,
    v.tail_le he hw ht hg hg', v.pairing, (norm_nonneg _).trans v.parts.sum.symm.le,
    v.triangle hw ht hg⟩

theorem Vector.shell_sum (v : Vector R γ t E) :
    ‖v.shell‖ ^ 2 = ∑ p ∈ E, ‖v.f p‖ ^ 2 := by
  rw [← (parseval v.shell).tsum_eq, tsum_eq_sum (s := E)]
  · exact Finset.sum_congr rfl fun p hp => by rw [v.cutoffF, ite_eq_left hp]
  · intro p hp
    simp [v.cutoffF, hp]

end Packing.Filler
