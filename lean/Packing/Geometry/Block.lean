-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Packing.Geometry.Local
public import Packing.Isometries

@[expose] public noncomputable section
open MeasureTheory Bornology Filter Set Topology
open scoped Function
namespace Packing

namespace Geometry
variable {d : ℕ}

structure Block (d : ℕ) where
  corner : X d
  side : ℝ
  pos : 0 < side

namespace Block
variable (Q : Block d)

def region : Set (X d) := shift (cube d Q.side) Q.corner

theorem mem (x : X d) :
    x ∈ Q.region ↔ ∀ i, Q.corner i < x i ∧ x i < Q.corner i + Q.side := by
  change (∀ i, x i - Q.corner i ∈ Ioo 0 Q.side) ↔ _
  simp only [mem_Ioo, sub_pos, sub_lt_iff_lt_add, add_comm]

theorem image : Q.region = IsometryEquiv.addRight Q.corner '' cube d Q.side := by
  ext x
  constructor
  · intro h
    exact ⟨x-Q.corner,h,sub_add_cancel x _⟩
  · rintro ⟨y,hy,rfl⟩
    change y+Q.corner-Q.corner ∈ cube d Q.side
    simpa using hy

theorem op : IsOpen Q.region :=
  (cube_open _ _).preimage (continuous_id.sub continuous_const)
theorem bd : IsBounded Q.region := by
  rw [Q.image]
  exact (IsometryEquiv.addRight Q.corner).isometry.lipschitzWith.isBounded_image (cube_bounded _ _)
theorem volume_eq : vol Q.region = Q.side^d := by
  rw [Q.image, motion_vol _ (cube_open _ _),cube_vol d Q.pos]

theorem convex : Convex ℝ Q.region := by
  intro x hx y hy a b ha hb hab
  rw [Q.mem] at hx hy ⊢
  intro i
  change Q.corner i < a * x i + b * y i ∧ a * x i + b * y i < Q.corner i + Q.side
  have h : Convex ℝ (Ioo (Q.corner i) (Q.corner i + Q.side)) := convex_Ioo _ _
  exact h (hx i) (hy i) ha hb hab

theorem dist_le (x : X d) (hx : x ∈ Q.region) (y : X d) (hy : y ∈ Q.region) :
    ‖x-y‖ ≤ ((d:ℝ)+1)*Q.side := by
  have hq := Q.pos
  have h : ‖x-y‖^2 ≤ (d:ℝ)*Q.side^2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc
      _ ≤ ∑ _ : Fin d, Q.side^2 := by
        refine Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
        change ‖x i-y i‖ ≤ Q.side
        rw [Real.norm_eq_abs,abs_le]
        obtain ⟨h₁,h₂⟩ := (Q.mem x).mp hx i
        obtain ⟨h₃,h₄⟩ := (Q.mem y).mp hy i
        constructor <;> linarith
      _ = _ := by simp
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  exact h.trans (mul_le_mul_of_nonneg_right (by nlinarith [Nat.cast_nonneg (α := ℝ) d]) (sq_nonneg _))

abbrev Bits (d : ℕ) := Fin d → Bool

def child (j : Bits d) : Block d where
  corner := WithLp.toLp 2 (fun i => Q.corner i + if j i then Q.side/2 else 0)
  side := Q.side/2
  pos := half_pos Q.pos

theorem child_sub (j : Bits d) : (Q.child j).region ⊆ Q.region := by
  intro x hx
  rw [Q.mem]
  intro i
  have h := ((Q.child j).mem x).mp hx i
  change Q.corner i + (if j i then Q.side/2 else 0) < x i ∧
    x i < Q.corner i + (if j i then Q.side/2 else 0) + Q.side/2 at h
  split at h <;> constructor <;> linarith [Q.pos]

theorem child_disjoint : Pairwise (Disjoint on fun j => (Q.child j).region) := by
  intro j k hjk
  rw [Function.onFun,disjoint_left]
  intro x hx hy
  apply hjk
  funext i
  have ha := ((Q.child j).mem x).mp hx i
  have hb := ((Q.child k).mem x).mp hy i
  change Q.corner i + (if j i then Q.side/2 else 0) < x i ∧
    x i < Q.corner i + (if j i then Q.side/2 else 0) + Q.side/2 at ha
  change Q.corner i + (if k i then Q.side/2 else 0) < x i ∧
    x i < Q.corner i + (if k i then Q.side/2 else 0) + Q.side/2 at hb
  cases hj : j i <;> cases hk : k i <;> simp [hj,hk] at ha hb ⊢ <;> linarith

theorem child_volume : vol (⋃ j, (Q.child j).region) = vol Q.region := by
  have h := measureReal_iUnion_fintype (μ := volume) Q.child_disjoint
    (fun j => (Q.child j).op.measurableSet) (fun j => (Q.child j).bd.measure_lt_top.ne)
  refine h.trans ?_
  change (∑ j, vol (Q.child j).region) = vol Q.region
  simp only [volume_eq, child, Finset.sum_const, Finset.card_univ, Bits,
    Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
  rw [← mul_pow]
  ring_nf

theorem child_ae : (⋃ j, (Q.child j).region) =ᵐ[volume] Q.region := by
  have hm := (isOpen_iUnion fun j => (Q.child j).op).measurableSet
  have hs := iUnion_subset Q.child_sub
  apply ae_eq_of_subset_of_measure_ge hs _ hm.nullMeasurableSet Q.bd.measure_lt_top.ne
  exact (ENNReal.toReal_le_toReal Q.bd.measure_lt_top.ne
    (Q.bd.subset hs).measure_lt_top.ne).mp Q.child_volume.ge

end Block
end Geometry
end Packing
