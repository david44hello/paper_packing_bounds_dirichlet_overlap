-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Packing.Geometry.Collars

@[expose] public noncomputable section
open MeasureTheory Bornology Filter Set Topology
open scoped Function
namespace Packing

open Metric
namespace Geometry.Block
variable {d n : ℕ} {b : ℝ} {x : X d}

def window (x : X d) (h : 0 < b) : Block d where
  corner := WithLp.toLp 2 fun i => x i - 4*b
  side := 8*b
  pos := by positivity

def piece (Q : Block d) (x : X d) (h : 0 < b) : Block d where
  corner := WithLp.toLp 2 fun i =>
    max (Q.corner i) (min (x i) (Q.corner i + Q.side - b))
  side := b
  pos := h

lemma piece_sub (Q : Block d) (h : 0 < b) (hle : b ≤ Q.side) (x : X d) :
    (Q.piece x h).region ⊆ Q.region := by
  intro y hy
  rw [Q.mem]
  intro i
  obtain ⟨hl,hu⟩ := ((Q.piece x h).mem y).mp hy i
  let r := min (x i) (Q.corner i + Q.side - b)
  change max (Q.corner i) r < y i at hl
  change y i < max (Q.corner i) r + b at hu
  have hr : max (Q.corner i) r ≤ Q.corner i+Q.side-b :=
    max_le (by linarith) (min_le_right _ _)
  exact ⟨(le_max_left _ _).trans_lt hl,by linarith⟩

lemma piece_window (Q : Block d) (h : 0 < b)
    (hx : x ∈ thickening (b/4) (Q.pad h).region) :
    (Q.piece x h).region ⊆ (window x h).region := by
  intro y hy
  rw [mem]
  intro i
  change x i-4*b < y i ∧ y i < x i-4*b+8*b
  have hh := (Q.mem_pad (by positivity : 0 < 2*b)).mp (Q.thick_pad h hx) i
  obtain ⟨hl,hu⟩ := ((Q.piece x h).mem y).mp hy i
  let r := min (x i) (Q.corner i + Q.side - b)
  change max (Q.corner i) r < y i at hl
  change y i < max (Q.corner i) r + b at hu
  have hr : x i-3*b ≤ r := le_min (by linarith) (by linarith [hh.2])
  have hm : max (Q.corner i) r ≤ x i+2*b :=
    max_le (by linarith [hh.1]) ((min_le_left _ _).trans (by linarith))
  constructor
  · linarith [le_max_right (Q.corner i) r]
  · linarith

theorem overlap (h : 0 < b) {L : Fin n → Block d}
    (hp : Pairwise (Disjoint on fun i => (L i).region)) (hw : ∀ i, b ≤ (L i).side) :
    Filler.Multiplicity (fun i => thickening (b/4) ((L i).pad h).region) (8^d) := by
  classical
  intro x
  let T := fun i => thickening (b/4) ((L i).pad h).region
  let D := fun i => if x ∈ T i then ((L i).piece x h).region else ∅
  have hh (i) : D i ⊆ (L i).region ∧ D i ⊆ (window x h).region ∧ IsOpen (D i) := by
    unfold D
    split
    · rename_i hx
      exact ⟨(L i).piece_sub h (hw i) x, (L i).piece_window h hx, ((L i).piece x h).op⟩
    · exact ⟨empty_subset _,empty_subset _,isOpen_empty⟩
  have hd : Pairwise (Disjoint on D) :=
    fun i j hij => (hp hij).mono (hh i).1 (hh j).1
  have hv (i) : vol (D i) = (T i).indicator (fun _ => (1:ℝ)) x * b^d := by
    by_cases hx : x ∈ T i
    · rw [show D i = ((L i).piece x h).region from ite_eq_left hx, volume_eq,indicator_of_mem hx,one_mul]
      rfl
    · simp [D,hx,vol]
  apply le_of_mul_le_mul_right _ (pow_pos h d)
  rw [Finset.sum_mul,← mul_pow]
  calc
    _ = ∑ i, vol (D i) := Finset.sum_congr rfl fun i _ => (hv i).symm
    _ = vol (⋃ i, D i) := (measureReal_iUnion_fintype (μ := volume) hd
      (fun i => (hh i).2.2.measurableSet)
      (fun i => ((L i).bd.subset (hh i).1).measure_lt_top.ne)).symm
    _ ≤ vol (window x h).region := measureReal_mono
      (iUnion_subset fun i => (hh i).2.1) (window x h).bd.measure_lt_top.ne
    _ = _ := (window x h).volume_eq

end Geometry.Block
end Packing
