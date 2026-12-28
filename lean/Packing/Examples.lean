-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Packing.CubeExamples
public import Packing.PhaseCosts.Fubini
public import Packing.Definitions

open MeasureTheory Set
@[expose] public noncomputable section
namespace DrumPacking.Example
open Packing.PhaseCosts
open Boxes

def axes (m : ℕ) : Frame m where
  toFun u := pack u.fst u.snd
  invFun v := WithLp.toLp 2 (unpack v)
  left_inv v := by
    apply WithLp.ofLp_injective
    ext <;> simp [unpack]
  right_inv v := by
    ext i
    cases i using Fin.cases <;> simp [unpack]
  map_add' v w := by
    ext i
    cases i using Fin.cases <;> simp
  map_smul' a v := by
    ext i
    cases i using Fin.cases <;> simp
  norm_map' v := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq,Fin.sum_univ_succ]
    simp [EuclideanSpace.norm_sq_eq]

theorem slice_iff {m : ℕ} (x : ℝ) (y : X m) :
    y ∈ slice (axes m) (cube (m+1) 1) x ↔ x ∈ Ioo (0:ℝ) 1 ∧ y ∈ cube m 1 := by
  change pack x y ∈ cube (m+1) 1 ↔ _
  simp [cube,Fin.forall_fin_succ]

theorem stack {m : ℕ} (hm : 2 ≤ m) : Stack (cube (m+1) 1) 1 1 := by
  let D : Sides m 1 := ⟨fun _ => 1,one_pos,monotone_const,
    ⟨⟨⟨0,by omega⟩,rfl⟩,by rintro _ ⟨_,rfl⟩; exact le_rfl⟩⟩
  have hh : heights (axes m) (cube (m+1) 1) = Ioo 0 1 := by
    ext x
    change (∃ y, y ∈ slice _ _ _) ↔ _
    simp only [slice_iff]
    exact ⟨fun ⟨_,hx,_⟩ => hx, fun hx => ⟨_,hx,Packing.cube_nonempty m one_pos |>.choose_spec⟩⟩
  refine ⟨axes m,D,Packing.cube_open _ _,Packing.cube_bounded _ _,
    Packing.cube_nonempty _ one_pos,?_,?_⟩
  · apply Filter.Eventually.of_forall
    intro x
    constructor
    · intro y hy z hz a b ha hb hab
      obtain ⟨hx,hy'⟩ := (slice_iff x y).mp hy
      have hz' := ((slice_iff x z).mp hz).2
      refine (slice_iff x _).mpr ⟨hx,fun i => ?_⟩
      exact convex_Ioo (0:ℝ) 1 (hy' i) (hz' i) ha hb hab
    · refine ⟨fun _ => 0,fun y hy i => ?_⟩
      have h := ((slice_iff x y).mp hy).2 i
      simpa [D] using Ioo_subset_Icc_self h
  · change 1 * axial (axes m) (cube (m+1) 1) * D.size ≤ Packing.vol (Packing.cube (m+1) 1)
    rw [axial,hh,Packing.cube_vol _ one_pos]
    simp [D,Sides.size,Real.volume_real_Ioo]

theorem joint {m : ℕ} (hm : 2 ≤ m) :
    Stack (cube (m+1) 1) 1 1 ∧ Config (cube (m+1) 1) (cube 0 1) (m+1) 1 0 := by
  have h := Packing.unit_config (d := m+1) (by omega)
  exact ⟨stack hm,h.op,h.bd,h.ne,h.base_op,h.base_bd,h.base_ne,h.free,h.density,h.error,h.seq⟩

end DrumPacking.Example
