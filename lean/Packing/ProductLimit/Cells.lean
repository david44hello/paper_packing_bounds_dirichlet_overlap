-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Cover the signed lattice cells by a ball and contain a smaller ball.
module
public import Packing.Core

@[expose] public noncomputable section
open MeasureTheory Bornology Filter Set Topology
open scoped ENNReal
namespace Packing.ProductLimit
open Classical

/- The index u represents the strictly positive multi-index u + 1.
All sign choices are grouped into a single cell of volume 2^r. -/
variable {r : ℕ}

def corner (u : Fin r → ℕ) : X r := WithLp.toLp 2 fun i => (u i : ℝ) + 1

def shell (k : ℕ) := {x : ℝ | (k:ℝ) ≤ |x| ∧ |x| < (k:ℝ) + 1}

theorem shell_eq (k : ℕ) : shell k =
    Ioo (-((k:ℝ)+1)) ((k:ℝ)+1) \ Ioo (-(k:ℝ)) (k:ℝ) := by
  ext x
  simp only [shell, mem_ofPred_eq, Set.mem_sdiff, mem_Ioo, ← abs_lt, not_lt]
  exact and_comm

theorem shell_meas (k : ℕ) : MeasurableSet (shell k) := by
  rw [shell_eq]
  exact measurableSet_Ioo.diff measurableSet_Ioo

theorem shell_volume (k : ℕ) : volume (shell k) = 2 := by
  have h : Ioo (-(k:ℝ)) (k:ℝ) ⊆ Ioo (-((k:ℝ)+1)) ((k:ℝ)+1) :=
    Ioo_subset_Ioo (by linarith) (by linarith)
  have ht : volume (shell k) ≠ ⊤ := by
    rw [shell_eq]
    exact measure_ne_top_of_subset sdiff_subset (by finiteness)
  apply (ENNReal.toReal_eq_toReal_iff' ht (by finiteness)).mp
  rw [← measureReal_def, shell_eq, measureReal_sdiff h measurableSet_Ioo,
    Real.volume_real_Ioo_of_le (by linarith [Nat.cast_nonneg (α := ℝ) k]),
    Real.volume_real_Ioo_of_le (by linarith [Nat.cast_nonneg (α := ℝ) k])]
  norm_num
  ring

def cell (u : Fin r → ℕ) : Set (X r) :=
  WithLp.ofLp ⁻¹' (univ.pi fun i => shell (u i))

theorem cell_iff {u : Fin r → ℕ} {x : X r} : x ∈ cell u ↔
    ∀ i, (u i : ℝ) ≤ |x i| ∧ |x i| < (u i : ℝ) + 1 := by
  simp [cell, Set.pi, shell]

theorem cell_meas (u : Fin r → ℕ) : MeasurableSet (cell u) :=
  (MeasurableSet.univ_pi (fun i => shell_meas (u i))).preimage
    (PiLp.volume_preserving_ofLp (Fin r)).measurable

theorem cell_volume (u : Fin r → ℕ) : volume (cell u) = 2 ^ r := by
  rw [cell, (PiLp.volume_preserving_ofLp (Fin r)).measure_preimage
    (MeasurableSet.univ_pi (fun i => shell_meas (u i))).nullMeasurableSet]
  rw [show volume (univ.pi (fun i => shell (u i))) = ∏ i, volume (shell (u i))
      from Measure.pi_pi (fun _ : Fin r => volume) _]
  simp [shell_volume]

theorem cell_disjoint {u v : Fin r → ℕ} (h : u ≠ v) : Disjoint (cell u) (cell v) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  apply h
  funext i
  have h₁ := (cell_iff.mp hx i).1.trans_lt (cell_iff.mp hy i).2
  have h₂ := (cell_iff.mp hy i).1.trans_lt (cell_iff.mp hx i).2
  have h₃ : u i < v i + 1 := by exact_mod_cast h₁
  have h₄ : v i < u i + 1 := by exact_mod_cast h₂
  omega

theorem norm_le_of_coord {x y : X r} (h : ∀ i, |x i| ≤ |y i|) : ‖x‖ ≤ ‖y‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  exact Finset.sum_le_sum fun i _ => sq_le_sq.mpr (h i)

theorem norm_le_corner {u : Fin r → ℕ} {x : X r} (hx : x ∈ cell u) : ‖x‖ ≤ ‖corner u‖ := by
  apply norm_le_of_coord
  intro i
  exact (cell_iff.mp hx i).2.le.trans (le_abs_self _)

def diagonal (r : ℕ) : X r := WithLp.toLp 2 fun _ => 1

theorem exists_cell (x : X r) : ∃ u, x ∈ cell u ∧ ‖corner u‖ ≤ ‖x‖ + ‖diagonal r‖ := by
  let u := fun i => ⌊|x i|⌋₊
  let y : X r := WithLp.toLp 2 fun i => |x i|
  have hy : ‖y‖ ≤ ‖x‖ := norm_le_of_coord (fun i => (abs_abs _).le)
  refine ⟨u, cell_iff.mpr (fun i => ⟨Nat.floor_le (abs_nonneg _), Nat.lt_floor_add_one _⟩), ?_⟩
  refine le_trans ?_ ((norm_add_le y (diagonal r)).trans (add_le_add_left hy _))
  apply norm_le_of_coord
  intro i
  change |(u i:ℝ)+1| ≤ |(|x i| + 1)|
  rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  exact add_le_add_left (Nat.floor_le (abs_nonneg _)) _

theorem finite_lattice (r : ℕ) (t : ℝ) : {u : Fin r → ℕ | ‖corner u‖ ≤ t}.Finite := by
  refine (Set.Finite.pi' (fun _ : Fin r => Set.finite_Iic ⌈t⌉₊)).subset ?_
  intro u hu i
  have h := (PiLp.norm_apply_le (corner u) i).trans (show ‖corner u‖ ≤ t from hu)
  rw [Real.norm_eq_abs] at h
  have hi : (u i:ℝ) + 1 ≤ t := (le_abs_self _).trans h
  have hi' : (u i:ℝ) ≤ ⌈t⌉₊ := by linarith [Nat.le_ceil t]
  exact Nat.cast_le.mp hi'

def lattice (r : ℕ) (t : ℝ) := (finite_lattice r t).toFinset

@[simp] theorem lattice_mem {u : Fin r → ℕ} {t : ℝ} :
    u ∈ lattice r t ↔ ‖corner u‖ ≤ t := Set.Finite.mem_toFinset _

def cells (r : ℕ) (t : ℝ) := ⋃ u ∈ lattice r t, cell u

theorem cells_volume (r : ℕ) (t : ℝ) :
    volume.real (cells r t) = (lattice r t).card * (2:ℝ)^r := by
  rw [cells, measureReal_biUnion_finset (fun _ _ _ _ h => cell_disjoint h)
    (fun u _ => cell_meas u) (fun u _ => by rw [cell_volume]; finiteness)]
  simp [measureReal_def, cell_volume]

theorem cells_upper (r : ℕ) (t : ℝ) : cells r t ⊆ Metric.closedBall 0 t := by
  intro x hx
  obtain ⟨u,hu,hx⟩ := mem_iUnion₂.mp hx
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (norm_le_corner hx).trans (lattice_mem.mp hu)

theorem cells_lower (r : ℕ) (t : ℝ) :
    Metric.closedBall (0 : X r) (t - ‖diagonal r‖) ⊆ cells r t := by
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right] at hx
  obtain ⟨u,hu,h⟩ := exists_cell x
  exact mem_iUnion₂.mpr ⟨u,lattice_mem.mpr (h.trans (le_sub_iff_add_le.mp hx)),hu⟩

end Packing.ProductLimit
