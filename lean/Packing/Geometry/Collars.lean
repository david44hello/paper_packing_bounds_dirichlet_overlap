-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Packing.Geometry.Selection

@[expose] public noncomputable section
open MeasureTheory Bornology Filter Set Topology
open scoped Function
namespace Packing

open Metric
namespace Geometry.Block
variable {d : ℕ} {b : ℝ} {x y : X d}

def pad (Q : Block d) (h : 0 < b) : Block d where
  corner := WithLp.toLp 2 fun i => Q.corner i - b
  side := Q.side + 2*b
  pos := add_pos Q.pos (by positivity)

def inner (Q : Block d) (h : 0 < b) (hle : b ≤ Q.side) : Block d where
  corner := WithLp.toLp 2 fun i => Q.corner i + b/4
  side := Q.side - b/2
  pos := by linarith

lemma mem_pad (Q : Block d) (h : 0 < b) :
    x ∈ (Q.pad h).region ↔ ∀ i, Q.corner i - b < x i ∧ x i < Q.corner i + Q.side + b := by
  rw [mem]
  apply forall_congr'
  intro i
  change (_ ∧ x i < Q.corner i-b + (Q.side+2*b)) ↔ _
  rw [show Q.corner i-b + (Q.side+2*b) = Q.corner i + Q.side + b by ring]
  rfl

lemma mem_inner (Q : Block d) (h : 0 < b) (hle : b ≤ Q.side) :
    x ∈ (Q.inner h hle).region ↔
    ∀ i, Q.corner i + b/4 < x i ∧ x i < Q.corner i + Q.side - b/4 := by
  rw [mem]
  apply forall_congr'
  intro i
  change (_ ∧ x i < Q.corner i+b/4 + (Q.side-b/2)) ↔ _
  rw [show Q.corner i+b/4 + (Q.side-b/2) = Q.corner i + Q.side - b/4 by ring]
  rfl

lemma near {r : ℝ} (h : dist x y < r) (i : Fin d) :
    x i - y i < r ∧ y i - x i < r := by
  have hh : |x i - y i| < r := (PiLp.norm_apply_le (x-y) i).trans_lt
    (by rwa [dist_eq_norm] at h)
  exact abs_sub_lt_iff.mp hh

lemma depth (Q : Block d) (h : 0 < b) :
    thickening b Q.region ⊆ (Q.pad h).region := by
  intro x hx
  obtain ⟨y,hy,hxy⟩ := mem_thickening_iff.mp hx
  rw [mem_pad]
  intro i
  have hi := (Q.mem y).mp hy i
  constructor <;> linarith [(near hxy i).1,(near hxy i).2]

lemma padded (Q : Block d) (h : 0 < b) : Q.region ⊆ (Q.pad h).region :=
  (self_subset_thickening h _).trans (Q.depth h)

lemma thick_pad (Q : Block d) (h : 0 < b) :
    thickening (b/4) (Q.pad h).region ⊆ (Q.pad (by positivity : 0 < 2*b)).region := by
  intro x hx
  obtain ⟨y,hy,hxy⟩ := mem_thickening_iff.mp hx
  rw [mem_pad]
  intro i
  have hi := (Q.mem_pad h).mp hy i
  constructor <;> linarith [(near hxy i).1,(near hxy i).2]

lemma thick_sdiff (Q : Block d) (h : 0 < b) (hle : b ≤ Q.side) :
    thickening (b/4) ((Q.pad h).region \ Q.region) ⊆
      (Q.pad (by positivity : 0 < 2*b)).region \ (Q.inner h hle).region := by
  intro x hx
  obtain ⟨y,⟨hy,hn⟩,hxy⟩ := mem_thickening_iff.mp hx
  refine ⟨Q.thick_pad h (mem_thickening_iff.mpr ⟨y,hy,hxy⟩),?_⟩
  intro hi
  apply hn
  rw [mem]
  intro i
  have h₀ := (Q.mem_inner h hle).mp hi i
  constructor <;> linarith [(near hxy i).1,(near hxy i).2]

def collarConstant (d : ℕ) : ℝ := 5*d*5^(d-1)

lemma thick_cost (Q : Block d) (h : 0 < b) (hle : b ≤ Q.side) :
    vol (thickening (b/4) ((Q.pad h).region \ Q.region)) ≤
      collarConstant d * b * Q.side^(d-1) := by
  let I := Q.inner h hle
  let O := Q.pad (by positivity : 0 < 2*b)
  have hsub : I.region ⊆ O.region := by
    intro x hx
    rw [mem_pad]
    intro i
    have hu := (Q.mem_inner h hle).mp hx i
    constructor <;> linarith
  have hvol : vol (O.region \ I.region) = O.side^d - I.side^d := by
    rw [← O.volume_eq,← I.volume_eq]
    exact measureReal_sdiff hsub I.op.measurableSet O.bd.measure_lt_top.ne
  refine le_trans (measureReal_mono (Q.thick_sdiff h hle)
    (O.bd.subset sdiff_subset).measure_lt_top.ne) ?_
  change vol (O.region \ I.region) ≤ _
  rw [hvol]
  have he : I.side ≤ O.side := by dsimp [I,O,pad,inner]; linarith
  have ha : O.side-I.side ≤ 5*b := by dsimp [I,O,pad,inner]; linarith
  have hu : O.side ≤ 5*Q.side := by dsimp [O,pad]; linarith
  refine (le_abs_self _).trans ((abs_pow_sub_pow_le O.side I.side d).trans ?_)
  rw [abs_of_pos O.pos,abs_of_pos I.pos,max_eq_left he,abs_of_nonneg (sub_nonneg.mpr he)]
  calc
    _ ≤ (5*b)*d*(5*Q.side)^(d-1) := by have := O.pos; gcongr
    _ = _ := by rw [mul_pow]; unfold collarConstant; ring

end Geometry.Block
end Packing
