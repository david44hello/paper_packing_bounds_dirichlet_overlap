-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Section 3. The signed block comparison from Fourier compression data.
module
public import Packing.Stability.Signed
public import Packing.Stability.Diagonal

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal Asymptotics
namespace Packing.Stability
open Classical
variable {d : ℕ} {F S : Set (X d)} {M : ℝ} {U : X d → ℝ}

open Diagonal
variable {κ : Cutoffs} {R l b δ : ℝ} {f : X d → ℝ}
  {V : Submodule ℂ (Modes d)} {n : ℕ}

def dispersion (R : ℝ) (i : Lattice d) := ‖wave R i‖ ^ 2 - 1
def lowered (R b δ : ℝ) (i : Lattice d) :=
  dispersion R i - δ * weight d b |dispersion R i|

def jSign (t : Bool) : ℝ := if t then -1 else 1
def jModified (t : Bool) : ℝ := if t then -2 else 1/2

def cutWeight (κ : Cutoffs) (R : ℝ) (i : Lattice d) :=
  κ.P (‖transverse (wave R i)‖^2) ^ 2

/-- Basic Fourier facts needed on a finite set of modes containing the supports of V.
The coordinates marked true are the range of sqrt(l)*X, the others the range of Y. -/
structure Compression (κ : Cutoffs) (M R l b δ : ℝ) (f U : X d → ℝ)
    (V : Submodule ℂ (Modes d)) (n : ℕ) where
  I : Finset (Lattice d)
  J : Finset (Lattice d)
  Z : Lattice d → Output n
  signs : Fin n → Bool
  read : V →ₗ[ℂ] (Lattice d → ℂ)
  write : (Lattice d → ℂ) →ₗ[ℂ] Modes d
  away : ∀ i ∈ I ∪ J, b ≤ deviation (wave R i)
  low : ∀ i ∈ I, dispersion R i ≤ 4 * (M+1)
  high : ∀ i ∈ J, 4 * (M+1) ≤ dispersion R i
  first : ∀ x : V, shiftedForm κ R l b δ f U x =
    primal (I ∪ J) Z (lowered R b δ) (jSign ∘ signs) (read x)
  second : ∀ x, fullForm κ R (l/2) f U (write x) =
    primal (I ∪ J) Z (dispersion R) (jModified ∘ signs) x
  diagonal : ∀ i ∈ I,
    ‖Z i‖^2 = l * average R f * cutWeight κ R i + average R U
  op : ∀ u : Output n, (∑ i ∈ J, ‖inner ℂ u (Z i)‖^2) ≤ (l+M) * ‖u‖^2

/-- Fourier compression in §3.3, derived from the analytic factors in Gram. -/
def Compressible (d : ℕ) (κ : Cutoffs) : Prop :=
  ∀ M R l b δ : ℝ, 0 < M → 0 < R → l ∈ Ioo (0 : ℝ) (1/8) →
  b ∈ Ioo (0 : ℝ) (1/8) → δ ∈ Ioc (0 : ℝ) (1/2) →
  ∀ f U : X d → ℝ, Potential (cube d R) f 1 → Potential (cube d R) U M →
    ∀ V, Negative (shiftedForm κ R l b δ f U) V → (∀ u ∈ V, retained R b u) →
      ∃ n : ℕ, Nonempty (Compression κ M R l b δ f U V n)

/-- Radial sums proved in Tail. Only the unrestricted sum can depend on M. -/
def RadialSums (d : ℕ) (κ : Cutoffs) (A : ℝ) : Prop :=
  ∀ M : ℝ, 0 < M → ∃ C : ℝ, 0 < C ∧ ∀ b : ℝ, b ∈ Ioo (0 : ℝ) (1/8) →
  ∀ᶠ R in atTop, ∀ I : Finset (Lattice d),
    (∀ i ∈ I, b ≤ deviation (wave R i)) → (∀ i ∈ I, dispersion R i ≤ 4 * (M+1)) →
    (∑ i ∈ I, densityWeight d b (dispersion R i) * cutWeight κ R i) ≤ A * R^d ∧
    (∑ i ∈ I, densityWeight d b (dispersion R i)) ≤ C * R^d

theorem output_gap (s : Fin n → Bool) (u : Output n) :
    form Finset.univ (jModified ∘ s) (coord n u) ≤
      form Finset.univ (jSign ∘ s) (coord n u) - ‖u‖^2 / 2 := by
  rw [EuclideanSpace.norm_sq_eq, form, form, Finset.sum_div, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  change jModified (s i) * ‖u i‖^2 ≤ jSign (s i) * ‖u i‖^2 - ‖u i‖^2 / 2
  cases s i <;> norm_num [jModified, jSign] <;> nlinarith [sq_nonneg ‖u i‖]

theorem dual_gap (I : Finset (Lattice d)) (Z : Lattice d → Output n)
    (s : Fin n → Bool) (u : Output n) :
    dual I Z (dispersion R) (jModified ∘ s) u ≤
      dual I Z (lowered R b δ) (jSign ∘ s) u - ‖u‖^2 / 2 +
        ∑ i ∈ I, diagonalChange d b δ (dispersion R i) * ‖inner ℂ u (Z i)‖^2 := by
  have he : (∑ i ∈ I, diagonalChange d b δ (dispersion R i) * ‖inner ℂ u (Z i)‖^2) =
      form I (fun i => (lowered R b δ i)⁻¹) (pull Z u) -
      form I (fun i => (dispersion R i)⁻¹) (pull Z u) := by
    rw [form, form, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [norm_inner_symm, ← sub_mul]
    rfl
  rw [he]
  unfold dual
  linarith only [output_gap s u]

theorem Compression.high_bound (p : Compression κ M R l b δ f U V n)
    (hM : 0 < M) (hl : l ∈ Ioo (0 : ℝ) (1/8)) (hb : b ∈ Ioo (0 : ℝ) (1/8)) (u : Output n) :
    (∑ i ∈ p.J, densityWeight d b (dispersion R i) * ‖inner ℂ u (p.Z i)‖^2) ≤ ‖u‖^2 / 4 := by
  have hp : 0 < 4 * (M + 1) := by positivity
  calc
    _ ≤ (4 * (M+1))⁻¹ * ∑ i ∈ p.J, ‖inner ℂ u (p.Z i)‖^2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have h1 := (p.high i hi).trans (le_abs_self _)
      have h := weight_bounds d hb (p.away i (Finset.mem_union_right _ hi))
      have hx := hp.trans_le h1
      unfold densityWeight
      refine (div_le_div_of_nonneg_right h.2 (sq_nonneg _)).trans ?_
      change |dispersion R i| / |dispersion R i|^2 ≤ _
      exact le_trans (le_of_eq (show |dispersion R i| / |dispersion R i|^2 =
        |dispersion R i|⁻¹ by field_simp)) (inv_anti₀ hp h1)
    _ ≤ (4 * (M+1))⁻¹ * ((l+M) * ‖u‖^2) :=
      mul_le_mul_of_nonneg_left (p.op u) (by positivity)
    _ ≤ _ := by
      rw [inv_mul_le_iff₀ hp]
      nlinarith [mul_le_mul_of_nonneg_right hl.2.le (sq_nonneg ‖u‖)]

theorem Compression.low_bound (p : Compression κ M R l b δ f U V n)
    (hr : 0 < R) (hl : 0 < l) (hf : Potential (cube d R) f 1) (hu : Potential (cube d R) U M)
    {A C : ℝ} (hcut : (∑ i ∈ p.I, densityWeight d b (dispersion R i) * cutWeight κ R i) ≤ A * R^d)
    (hball : (∑ i ∈ p.I, densityWeight d b (dispersion R i)) ≤ C * R^d) :
    (∑ i ∈ p.I, densityWeight d b (dispersion R i) * ‖p.Z i‖^2) ≤
      (A * l * average R f + C * average R U) * R^d := by
  calc
    _ = l * average R f * (∑ i ∈ p.I, densityWeight d b (dispersion R i) * cutWeight κ R i) +
        average R U * (∑ i ∈ p.I, densityWeight d b (dispersion R i)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i hi => by rw [p.diagonal i hi]; ring
    _ ≤ _ := by
      linarith only [mul_le_mul_of_nonneg_left hcut (mul_nonneg hl.le (mean_nonneg hr hf)),
        mul_le_mul_of_nonneg_left hball (mean_nonneg hr hu)]


theorem block_costs {A : ℝ} (hcomp : Compressible d κ) (hsum : RadialSums d κ A) :
    BlockCosts d κ A := by
  intro M hM
  obtain ⟨C,hC,h⟩ := hsum M hM
  refine ⟨C,hC,?_⟩
  intro l b δ hl hb hδ
  filter_upwards [h b hb, eventually_gt_atTop 0] with R hR hr
  intro f U hf hu V hv hret
  obtain ⟨n,⟨p⟩⟩ := hcomp M R l b δ hM hr hl hb hδ f U hf hu V hv hret
  have hpos (i) (hi : i ∈ p.I ∪ p.J) : 0 < |dispersion R i| := hb.1.trans_le (p.away i hi)
  have hbound (i) (hi : i ∈ p.I ∪ p.J) :
      0 < δ * weight d b |dispersion R i| ∧
        δ * weight d b |dispersion R i| < |dispersion R i| := by
    have hw := weight_bounds d hb (p.away i hi)
    exact ⟨mul_pos hδ.1 hw.1,
      (mul_lt_of_lt_one_left hw.1 (by linarith [hδ.2] : δ < 1)).trans_le hw.2⟩
  have h0 (i) (hi : i ∈ p.I ∪ p.J) : dispersion R i ≠ 0 := abs_pos.mp (hpos i hi)
  have h1 (i) (hi : i ∈ p.I ∪ p.J) : lowered R b δ i ≠ 0 := by
    intro he
    have hq := (hbound i hi).2
    have he' : dispersion R i = δ * weight d b |dispersion R i| := sub_eq_zero.mp he
    have hp : 0 < dispersion R i := (hbound i hi).1.trans_eq he'.symm
    rw [abs_of_pos hp] at hq he'
    exact hq.ne he'.symm
  have h2 (i) (hi : i ∈ p.I ∪ p.J) (he : lowered R b δ i < 0) :
      dispersion R i < 0 := by
    by_contra! hh
    have hq := (hbound i hi).2
    rw [abs_of_nonneg hh] at hq
    unfold lowered at he
    rw [abs_of_nonneg hh] at he
    linarith
  have hj (i) : (jSign ∘ p.signs) i ≠ 0 := by cases he : p.signs i <;> norm_num [he,jSign]
  have hj' (i) : (jModified ∘ p.signs) i ≠ 0 := by cases he : p.signs i <;> norm_num [he,jModified]
  have hneg (i) : (jModified ∘ p.signs) i < 0 → (jSign ∘ p.signs) i < 0 := by
    cases hi : p.signs i <;> norm_num [hi,jModified,jSign]
  obtain ⟨j,m,q,hq,hq'⟩ := completions h1 h0 hj hj' h2 hneg p.read p.write p.first p.second
  obtain ⟨hc,hb'⟩ := hR p.I (fun i hi => p.away i (Finset.mem_union_left _ hi)) p.low
  refine ⟨j,m,n,q,⟨⟨p.I,p.J,p.Z,p.away,?_,p.high_bound hM hl hb,
    p.low_bound hr hl.1 hf hu hc hb'⟩⟩⟩
  intro u
  rw [hq,hq']
  exact dual_gap _ _ _ _

end Packing.Stability
