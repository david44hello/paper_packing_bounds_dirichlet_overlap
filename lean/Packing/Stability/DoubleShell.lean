-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Section 3. Dyadic summation and Hilbert-Schmidt estimation of the rows.
module
public import Packing.Stability.Schur

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal Asymptotics
namespace Packing.Stability
open Classical
variable {d : ℕ} {F S : Set (X d)} {M : ℝ} {U : X d → ℝ}

variable {R b A q : ℝ} {n k r : ℕ}

theorem log_cube {b : ℝ} (hb : b ∈ Ioo (0 : ℝ) (1/8)) :
    logFactor b ^ 3 ≤ 216 * (Real.sqrt b)⁻¹ := by
  have hp := hb.1
  have hl := logFactor_ge (show b ∈ Ioc (0 : ℝ) 1 from ⟨hb.1,by linarith [hb.2]⟩)
  have hle : logFactor b ≤ 6 * b ^ (-(1:ℝ)/6) := by
    have h := Real.log_le_sub_one_of_pos (show 0 < b ^ (-(1:ℝ)/6) by positivity)
    rw [Real.log_rpow hp] at h
    rw [logFactor_eq hp]
    linarith
  refine (pow_le_pow_left₀ (zero_le_one.trans hl) hle 3).trans_eq ?_
  rw [mul_pow, ← Real.rpow_mul_natCast hp.le, Real.sqrt_eq_rpow, ← Real.rpow_neg hp.le]
  norm_num

/-- One cell for each pair of dyadic indices. In dimension two the bound
q^(i+j), q=2^(-1/8), dominates the triangular sum on both triangles. -/
def cell (d : ℕ) (b q : ℝ) (i j : ℕ) : ℝ :=
  if d = 2 then (Real.sqrt b)⁻¹ * (q^i * q^j) else logFactor b ^ 2

def dyadicCost (d : ℕ) (b q : ℝ) (m : ℕ) :=
  logFactor b ^ 3 + ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, cell d b q i j

def seriesCost (A q : ℝ) := 216 + (1-q)⁻¹ ^ 2 + A^2

theorem sum_cells (d : ℕ) (hb : b ∈ Ioo (0 : ℝ) (1/8)) (hq : q ∈ Ioo (0 : ℝ) 1)
    {m : ℕ} (hm : (m : ℝ) ≤ A * logFactor b) :
    dyadicCost d b q m ≤ seriesCost A q * shellFactor d b := by
  have hl := logFactor_ge (show b ∈ Ioc (0 : ℝ) 1 from ⟨hb.1,by linarith [hb.2]⟩)
  unfold dyadicCost seriesCost shellFactor cell
  split
  · have hg : (∑ i ∈ Finset.range m, q^i) ≤ (1-q)⁻¹ := by
      simpa [tsum_geometric_of_lt_one hq.1.le hq.2] using
        (hasSum_geometric_of_lt_one hq.1.le hq.2).summable.sum_le_tsum
          (Finset.range m) (fun i _ => pow_nonneg hq.1.le i)
    have hsq := pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => pow_nonneg hq.1.le i) hg 2
    simp_rw [← Finset.mul_sum]
    rw [← Finset.sum_mul]
    have hnon : 0 ≤ (Real.sqrt b)⁻¹ := by positivity
    rw [sq] at hsq
    linarith only [log_cube hb, mul_le_mul_of_nonneg_left hsq hnon,
      mul_nonneg (sq_nonneg A) hnon]
  · simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hsq := pow_le_pow_left₀ (Nat.cast_nonneg m) hm 2
    have hg := pow_le_pow_right₀ hl (by decide : 3 ≤ 4)
    linarith only [mul_le_mul_of_nonneg_right hsq (sq_nonneg (logFactor b)), hg,
      pow_nonneg (zero_le_one.trans hl) 4,
      mul_nonneg (sq_nonneg ((1-q)⁻¹)) (pow_nonneg (zero_le_one.trans hl) 4)]

def pairWeight (R b : ℝ) (p s : Lattice d) : ℝ :=
  ‖wave R (p-s)‖^2 / (weight d b (deviation (wave R p)) * weight d b (deviation (wave R s)))

/-- The remaining geometric input per fixed difference. The first term covers
the part away from the sphere, the sum covers the two dyadic widths. -/
def CellBounds (d : ℕ) (A q R b : ℝ) : Prop :=
  ∀ k r : ℕ, ∀ p : Fin k → Lattice d, ∀ s : Fin r → Lattice d,
    Function.Injective p → Function.Injective s →
    (∀ i, ‖wave R (p i)‖ ≤ 2 ∧ b ≤ deviation (wave R (p i))) →
    (∀ j, b ≤ deviation (wave R (s j))) →
    ∀ ξ : Lattice d, ∃ m : ℕ, (m : ℝ) ≤ A * logFactor b ∧
      (∑ a ∈ (Finset.univ : Finset (Fin k × Fin r)).filter
        (fun a => p a.1 - s a.2 = ξ), pairWeight R b (p a.1) (s a.2)) ≤
          A * R^d * dyadicCost d b q m

/-- Row and Fourier coefficient data after normalizing by the weights.
The majorant E absorbs the dimensional multiplier constant and the two
Parseval masses. The linear isometry is the normalized input map. -/
structure Rows (J : Output n →ₗ[ℂ] Output k) (d : ℕ) (R b A z : ℝ) (r : ℕ) where
  p : Fin k → Lattice d
  s : Fin r → Lattice d
  inj_p : Function.Injective p
  inj_s : Function.Injective s
  out_modes : ∀ i, ‖wave R (p i)‖ ≤ 2 ∧ b ≤ deviation (wave R (p i))
  in_modes : ∀ j, b ≤ deviation (wave R (s j))
  input : Output n →ₗᵢ[ℂ] Output r
  row : Fin k → Output r
  apply_eq : ∀ i x, J x i = inner ℂ (row i) (input x)
  E : Lattice d → ℝ
  positive : ∀ ξ, 0 ≤ E ξ
  parseval : ∀ T : Finset (Lattice d), (∑ ξ ∈ T, E ξ) ≤ A * z
  multiplier : ∀ i j, ‖row i j‖^2 ≤ E (p i - s j) * pairWeight R b (p i) (s j)

theorem double_shell {J : Output n →ₗ[ℂ] Output k} {z : ℝ} (rows : Rows J d R b A z r)
    (hr : 0 < R) (hb : b ∈ Ioo (0 : ℝ) (1/8)) (hA : 0 < A) (hq : q ∈ Ioo (0 : ℝ) 1)
    (hg : CellBounds d A q R b)
    (m : ℕ) (v : Fin m → Output n) (hv : Orthonormal ℂ v) :
    (∑ i, ‖J (v i)‖^2) ≤ (A^2 * seriesCost A q) * z * shellFactor d b * R^d := by
  have hrow (j : Fin k) : (∑ i, ‖J (v i) j‖^2) ≤ ‖rows.row j‖^2 := by
    refine le_trans (le_of_eq ?_) ((hv.comp_linearIsometry rows.input).sum_inner_products_le
      (s := Finset.univ) (rows.row j))
    exact Finset.sum_congr rfl fun i _ => by rw [rows.apply_eq, norm_inner_symm]; rfl
  let ξ := fun a : Fin k × Fin r => rows.p a.1 - rows.s a.2
  let T := Finset.univ.image ξ
  let w := fun a : Fin k × Fin r => pairWeight R b (rows.p a.1) (rows.s a.2)
  let C := A * R^d * (seriesCost A q * shellFactor d b)
  have hC : 0 ≤ C := by unfold C seriesCost shellFactor; split <;> positivity
  have hmain : (∑ a, rows.E (ξ a) * w a) ≤ ∑ x ∈ T, rows.E x * C := by
    rw [← Finset.sum_fiberwise_of_maps_to (show Set.MapsTo ξ (Finset.univ : Finset (Fin k × Fin r)) T from fun i hi => Finset.mem_image_of_mem ξ hi)]
    refine Finset.sum_le_sum fun x _ => ?_
    obtain ⟨j,hj,hx⟩ := hg k r rows.p rows.s rows.inj_p rows.inj_s rows.out_modes rows.in_modes x
    let S := Finset.univ.filter (fun a => ξ a = x)
    have he : (∑ a ∈ S, rows.E (ξ a) * w a) = rows.E x * (∑ a ∈ S, w a) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
    refine he.le.trans (mul_le_mul_of_nonneg_left ?_ (rows.positive x))
    exact hx.trans (mul_le_mul_of_nonneg_left (sum_cells d hb hq hj) (by positivity))
  calc
    _ ≤ ∑ j, ‖rows.row j‖^2 := by
      simp_rw [EuclideanSpace.norm_sq_eq]
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun j _ => ?_
      exact (hrow j).trans_eq (EuclideanSpace.norm_sq_eq _)
    _ ≤ ∑ a, rows.E (ξ a) * w a := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_le_sum fun j _ => rows.multiplier i j
    _ ≤ _ := by
      rw [← Finset.sum_mul] at hmain
      refine (hmain.trans (mul_le_mul_of_nonneg_right (rows.parseval T) hC)).trans_eq ?_
      unfold C
      ring

end Packing.Stability
