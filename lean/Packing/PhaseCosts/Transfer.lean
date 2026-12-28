-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Packing.Core
public import Packing.PhaseCosts.Junction

@[expose] public noncomputable section
open MeasureTheory Set
namespace Packing.PhaseCosts
open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Smooth enough for the interval transfer with zero end data. The map
into paths need not be assumed injective, by strict negativity. -/
structure Paths (ι E : Type) [AddCommGroup E] [Module ℂ E] (R : ℝ) where
  z : E →ₗ[ℂ] (ℝ → ι → ℂ)
  dz : E →ₗ[ℂ] (ℝ → ι → ℂ)
  deriv : ∀ v t i, HasDerivAt (fun s => z v s i) (dz v t i) t
  cont : ∀ v i, Continuous (fun s => dz v s i)
  left : ∀ v, z v 0 = 0
  right : ∀ v, z v R = 0

variable {E : Type} [AddCommGroup E] [Module ℂ E] {R h : ℝ} {n : ℕ}

def interval (h : ℝ) (j : ℕ) := Set.Ioo ((j:ℝ)*h) (((j:ℝ)+1)*h)

def stepForm (Z : Paths ι E R) (h : ℝ) (n : ℕ) (A : ℕ → Mat ι) (v : E) :=
  ∑ j ∈ Finset.range n, ∫ t in interval h j,
    ((∑ i, ‖Z.dz v t i‖^2) - quad (A j) (Z.z v t))

omit [Fintype ι] [DecidableEq ι] in
theorem Paths.continuous (Z : Paths ι E R) (v : E) (i : ι) :
    Continuous (fun t => Z.z v t i) := continuous_iff_continuousAt.mpr
      fun t => (Z.deriv v t i).continuousAt

omit [DecidableEq ι] in
theorem step_mono (Z : Paths ι E R) {A B : ℕ → Mat ι}
    (hab : ∀ j < n, A j ≤ B j) (v : E) :
    stepForm Z h n B v ≤ stepForm Z h n A v := by
  classical
  have hc (C : Mat ι) : Continuous (fun t => (∑ i, ‖Z.dz v t i‖^2) - quad C (Z.z v t)) := by
    have h1 (i) := Z.cont v i
    have h2 (i) := Z.continuous v i
    unfold quad Matrix.mulVec dotProduct
    simp only [Pi.star_apply]
    fun_prop
  refine Finset.sum_le_sum fun j hj => ?_
  refine integral_mono ((hc (B j)).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)
    ((hc (A j)).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self) ?_
  exact fun t => sub_le_sub_left (quad_mono (hab j (Finset.mem_range.mp hj)) _) _

/-- Hermitian comparison deduced in RealTransfer from the high-frequency paper, version 2,
§2.3 (proof of Theorem 2.1, TeX 605–643), and the finite-matrix proof of Proposition
2.3 (TeX 716–750). The excess from 4U is positive semidefinite. The junction
cost is enlarged by the logarithmic inequality following (2.1). This version takes
complex Hermitian matrices, requiring realification of the real statement there. -/
def HermitianTransfer : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (E : Type) [AddCommGroup E] [Module ℂ E]
    [Module.Finite ℂ E] (R h : ℝ) (n : ℕ), 0 < h → 0 < n → (n:ℝ)*h = R →
  ∀ (Z : Paths ι E R) (B U : ℕ → Mat ι),
    (∀ j < n, (B j).PosDef) → (∀ j < n, (U j).PosSemidef) →
    (∀ v, v ≠ 0 → stepForm Z h n (fun j => B j * B j + (4:ℝ) • U j) v < 0) →
    ∃ c : ℕ → ℝ, (∀ j < n-1, ∃ r : Relative (B j) (B (j+1)), c j = logCost r) ∧
      Real.pi * Module.finrank ℂ E ≤ (∑ j ∈ Finset.range n,
        h * (tr (B j) + 4 * tr ((B j)⁻¹ * U j))) + ∑ j ∈ Finset.range (n-1), c j

/-- Field data for a uniform step approximation. H majorizes both signs
of each change of W. At step j its diagonal entries are p i squared times
δ j, with the sum of the δ j bounded by D. -/
structure Steps (ι : Type) [Fintype ι] [DecidableEq ι]
    (b p : ι → ℝ) (R G U₀ D : ℝ) where
  n : ℕ
  hn : 0 < n
  h : ℝ
  hh : 0 < h
  length : (n:ℝ)*h = R
  W : ℕ → Mat ι
  U : ℕ → Mat ι
  H : ℕ → Mat ι
  g : ℕ → ℝ
  u : ℕ → ℝ
  δ : ℕ → ℝ
  wpos : ∀ j < n, (W j).PosSemidef
  wle : ∀ j < n, W j ≤ diagR b * diagR b + diagR b * diagR b
  upos : ∀ j < n, (U j).PosSemidef
  wdiag : ∀ j < n, ∀ i, (W j i i).re = p i^2 * g j
  udiag : ∀ j < n, ∀ i, (U j i i).re = u j
  hpos : ∀ j < n-1, (H j).PosSemidef
  hdiag : ∀ j < n-1, ∀ i, (H j i i).re = p i^2 * δ j
  plus : ∀ j < n-1, W (j+1) - W j ≤ H j
  minus : ∀ j < n-1, W j - W (j+1) ≤ H j
  massG : (∑ j ∈ Finset.range n, h * g j) = G
  massU : (∑ j ∈ Finset.range n, h * u j) = U₀
  change : (∑ j ∈ Finset.range (n-1), δ j) ≤ D

def stepSquare (b : ι → ℝ) (l : ℝ) (W U : ℕ → Mat ι) (j : ℕ) :=
  diagR b * diagR b - l • W j + (4:ℝ) • U j

theorem step_bound [Module.Finite ℂ E] (ht : HermitianTransfer)
    {b p : ι → ℝ} {l G U₀ D : ℝ} (hb : ∀ i, 0 < b i) (hb' : ∀ i, b i ≤ 1)
    (ha : ∀ i, p i ≠ 0 → 1/2 ≤ b i) (hl : l ∈ Ioo (0:ℝ) (1/8))
    (Z : Paths ι E R) (s : Steps ι b p R G U₀ D)
    (hneg : ∀ v, v ≠ 0 → stepForm Z s.h s.n (stepSquare b l s.W s.U) v < 0) :
    Real.pi * Module.finrank ℂ E ≤
      R * (∑ i, b i) - l * ((∑ i, p i^2) * G / 2) + 4*l * ((∑ i, p i^2) * D) +
        8 * (∑ i, (b i)⁻¹) * U₀ := by
  let B := fun j => metric b l (s.W j)
  have hB (j) (hj : j < s.n) : (B j).PosDef := metric_pd hb hl (s.wpos j hj) (s.wle j hj)
  have hn (v) (hv : v ≠ 0) :
      stepForm Z s.h s.n (fun j => B j * B j + (4:ℝ) • s.U j) v < 0 := by
    refine lt_of_le_of_lt (step_mono Z ?_ v) (hneg v hv)
    intro j hj
    exact add_le_add (metric_square hb l (s.wpos j hj)) le_rfl
  obtain ⟨c,hc,htot⟩ := ht ι E R s.h s.n s.hh s.hn s.length Z B s.U hB s.upos hn
  have hjump : (∑ j ∈ Finset.range (s.n-1), c j) ≤ 4*l*(∑ i, p i^2)*D := by
    have hl' := hl.1
    refine le_trans ?_ (mul_le_mul_of_nonneg_left s.change
      (show 0 ≤ 4*l*(∑ i, p i^2) by positivity))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    have h := Finset.mem_range.mp hj
    obtain ⟨r,hr⟩ := hc j h
    rw [hr]
    exact junction hb ha hl (s.wpos j (by omega)) (s.wle j (by omega))
      (s.wpos (j+1) (by omega)) (s.wle (j+1) (by omega)) (s.hpos j h)
      (s.hdiag j h) (s.plus j h) (s.minus j h) r
  have hspeed : (∑ j ∈ Finset.range s.n, s.h * (tr (B j) +
      4 * tr ((B j)⁻¹ * s.U j))) ≤ R * (∑ i, b i) - l * ((∑ i, p i^2) * G / 2) +
      8 * (∑ i, (b i)⁻¹) * U₀ := by
    conv_rhs => simp only [← s.massG,← s.massU,← s.length]
    have he : (s.n:ℝ)*s.h*(∑ i, b i) = ∑ _j ∈ Finset.range s.n, s.h*(∑ i, b i) := by
      rw [Finset.sum_const,nsmul_eq_mul,Finset.card_range,mul_assoc]
    rw [he,Finset.mul_sum (s := Finset.range s.n),Finset.sum_div,
      Finset.mul_sum (s := Finset.range s.n),Finset.mul_sum (s := Finset.range s.n),
      ← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j hj => ?_
    have h := Finset.mem_range.mp hj
    refine (mul_le_mul_of_nonneg_left (speed hb hb' hl (s.wpos j h) (s.wle j h)
      (s.wdiag j h) (s.upos j h) (s.udiag j h)) s.hh.le).trans_eq ?_
    ring
  linarith only [htot,hjump,hspeed]

end Packing.PhaseCosts
