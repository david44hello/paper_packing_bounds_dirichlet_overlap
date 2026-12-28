-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Packing.Core
public import Packing.PeriodicExamples.Rectangular
public import Packing.PeriodicExamples.Configurations
public import Packing.Stacks

@[expose] public noncomputable section
open MeasureTheory Bornology Filter Set Topology
open scoped Pointwise
namespace Packing.Periodic

open Boxes
variable {m : ℕ} {b v : ℝ} {D : Sides m b} {A : Frame m} {U : Set (X (m+1))}

def line : X 1 ≃ₗᵢ[ℝ] ℝ where
  toLinearEquiv := (EuclideanSpace.equiv (Fin 1) ℝ).toLinearEquiv.trans
    (LinearEquiv.funUnique (Fin 1) ℝ ℝ)
  norm_map' x := by
    change ‖x 0‖ = ‖x‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp [EuclideanSpace.norm_sq_eq]

/-- The given frame identifies the first coordinate with height and the rest with the
horizontal space. The equality of the two dimension expressions is used only at the end. -/
def orient (A : Frame m) : X (1+m) ≃ₗᵢ[ℝ] X (m+1) where
  toLinearEquiv := ((split 1 m).toLinearEquiv.trans
    (line.toLinearEquiv.prodCongr (LinearEquiv.refl ℝ (X m)))).trans (coord A).toLinearEquiv
  norm_map' x := by
    change ‖A (WithLp.toLp 2 (line (split 1 m x).1,(split 1 m x).2))‖ = ‖x‖
    rw [A.norm_map]
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq x, Fin.sum_univ_add (a := 1) (b := m)]
    change ‖line (split 1 m x).1‖^2 + ‖(split 1 m x).2‖^2 = _
    rw [line.norm_map,EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    rfl

def aligned (A : Frame m) (U : Set (X (m+1))) := (orient A).symm '' U

lemma mem_aligned {x : X (1+m)} :
    x ∈ aligned A U ↔ (split 1 m x).2 ∈ slice A U (line (split 1 m x).1) := by
  change x ∈ (orient A).symm '' U ↔ orient A x ∈ U
  constructor
  · rintro ⟨y,hy,rfl⟩
    simpa using hy
  · exact fun hx => ⟨_,hx,(orient A).symm_apply_apply x⟩

/-- The actual base in one Euclidean dimension. -/
def base (A : Frame m) (U : Set (X (m+1))) := projection 1 m (aligned A U)

lemma base_eq (A : Frame m) (U : Set (X (m+1))) :
    base A U = line ⁻¹' heights A U := by
  ext x
  constructor
  · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
    exact ⟨_,mem_aligned.mp hy⟩
  · rintro ⟨y,hy⟩
    refine ⟨(x,y), ⟨(split 1 m).symm (x,y),mem_aligned.mpr ?_,(split 1 m).apply_symm_apply _⟩,rfl⟩
    rw [(split 1 m).apply_symm_apply]
    exact hy

lemma base_vol (A : Frame m) (ho : IsOpen U) : vol (base A U) = axial A U := by
  rw [base_eq,vol,line.measurePreserving.measure_preimage
    (heights_open ho A).measurableSet.nullMeasurableSet]
  rfl

lemma axial_pos (A : Frame m) (ho : IsOpen U) (hb : IsBounded U) (hn : U.Nonempty) :
    0 < axial A U := by
  rw [← base_vol A ho]
  exact vol_pos (projection_open ((orient A).symm.toHomeomorph.isOpenMap _ ho))
    (projection_bd ((orient A).symm.toContinuousLinearEquiv.toContinuousLinearMap.lipschitzWith.isBounded_image hb))
    (projection_ne (hn.image _))

theorem edges_disjoint (h : Layout U v A D) {z : lattice (edges D)} (hz : z ≠ 0) :
    Disjoint (aligned A U) (shift (aligned A U) (lift 1 (edges D) z)) := by
  apply disjoint_left.mpr
  intro x hx hy
  have hs := mem_aligned.mp (show x - lift 1 (edges D) z ∈ aligned A U from hy)
  rw [map_sub,split_lift,Prod.fst_sub,Prod.snd_sub,sub_zero] at hs
  exact slice_separated h hz (mem_aligned.mp hx) hs

theorem edges_fraction (h : Layout U v A D) : fraction 1 (aligned A U) (edges D) = 0 := by
  have he (i : Fin 1) :
      affected (fun _ : Fin 1 => aligned A U) (periods 1 (edges D)) i = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro x ⟨hx,j,_,⟨z,rfl⟩,hne,hy⟩
    have hz : z ≠ 0 := by
      intro hz
      exact hne.elim (fun hn => hn (Subsingleton.elim _ _)) (fun hn => hn (by rw [hz,map_zero]))
    exact disjoint_left.mp (edges_disjoint h hz) hx hy
  simp [fraction,overlap,he,vol]

def filling (U : Set (X (m+1))) (A : Frame m) (D : Sides m b) :=
  vol U / (axial A U * D.size)

lemma filling_bounds (h : Layout U v A D) : filling U A D ∈ Icc v 1 := by
  have hp := mul_pos (axial_pos A h.op h.bd h.ne) D.size_pos
  exact ⟨(le_div_iff₀ hp).mpr (by rw [← mul_assoc]; exact h.fills),
    (div_le_iff₀ hp).mpr (by rw [one_mul]; exact h.upper)⟩

/-- Use all horizontal directions. The base is the true projection and the overlap is zero,
even when the box containing a section varies with height. -/
theorem moving_config (h : Layout U v A D) (hm : 1 ≤ m) (hv : 1/2 ≤ v) :
    Config U (base A U) m (filling U A D) 0 := by
  have he : vol U / (covol (edges D) * vol (base A U)) = filling U A D := by
    rw [edges_covol, base_vol A h.op,mul_comm]
    rfl
  have hρ : vol U / (covol (edges D) * vol (base A U)) ∈ Icc (1/2 : ℝ) 2 := by
    rw [he]
    exact ⟨hv.trans (filling_bounds h).1, (filling_bounds h).2.trans (by norm_num)⟩
  have hc := projected_config (Nat.add_comm 1 m) (orient A).symm.toIsometryEquiv
    (edges D) hm h.op h.bd h.ne hρ
  change Config U (base A U) m (vol U / (covol (edges D) * vol (base A U)))
    (fraction 1 (aligned A U) (edges D)) at hc
  rwa [he,edges_fraction h] at hc

/-- The nearly full moving-box example follows from the stated stacks corollary.
The constants depend only on the dimension. -/
theorem moving_bound (hc : Stacks) (m : ℕ) (hm : 2 ≤ m) :
    ∃ c η : ℝ, 0 < c ∧ 0 < η ∧ η ≤ 1/2 ∧
      ∀ {U : Set (X (m+1))} {b : ℝ}, Stack U (1-η) b →
        ∀ k : ℝ, 0 < k →
          c * vol U * k^(m+1) / (1+k*b) ≤ L (m+1) * vol U * k^(m+1) - N U (k^2) := by
  obtain ⟨c,ε,hc,hε,H⟩ := hc m hm (1/2) (by norm_num)
  let η := min ε (1/2)
  have hη : η ≤ 1/2 := min_le_right _ _
  refine ⟨c,η,hc,lt_min hε (by norm_num),hη,?_⟩
  rintro U b ⟨A,D,h⟩
  have hv : 1/2 ≤ 1-η := by linarith
  have hs : Stack U (1/2) b := by
    refine ⟨A,D,h.op,h.bd,h.ne,h.sections,?_⟩
    have hp := axial_pos A h.op h.bd h.ne
    exact le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hv hp.le)
      D.size_pos.le) h.fills
  exact H hs (moving_config h (by omega) hv)
    ((sub_le_sub_left (min_le_left ε (1/2)) 1).trans (filling_bounds h).1)
    hε.le (fun he => by omega)

end Packing.Periodic
