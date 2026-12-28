-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Packing.Core
public import Packing.PeriodicExamples.Truncation

@[expose] public noncomputable section
open MeasureTheory Bornology Filter Set Topology
open scoped Pointwise
namespace Packing.Periodic

open Classical
variable {r : ℕ} (b : Basis r)

/-- Only a surface-order number of lattice sites lie in a fixed strip along the faces. -/
theorem strip_bound {a d : ℝ} (had : a ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ R : ℝ in atTop,
      (((points b R a \ points b R d).card : ℕ) : ℝ) ≤ C * R^(r-1) := by
  obtain ⟨c,hc,h₁⟩ := count_bounds b a
  obtain ⟨e,he,h₂⟩ := count_bounds b d
  let K := 2*(d+e) - 2*(a-c)
  have hk : 0 ≤ K := by unfold K; linarith
  refine ⟨(K*r*2^(r-1)+1) / covol b, div_pos (by positivity) (covol_pos b), ?_⟩
  filter_upwards [h₁,h₂,eventually_ge_atTop (2*(d+e)),eventually_ge_atTop (-2*(a-c)),
    eventually_gt_atTop (0:ℝ)] with R hR hR' hlow hhigh hp
  have hs : points b R d ⊆ points b R a := by
    intro z hz
    rw [mem_points] at hz ⊢
    exact fun i => ⟨had.trans_lt (hz i).1,(hz i).2.trans_le (by linarith)⟩
  rw [Finset.card_sdiff_of_subset hs, Nat.cast_sub (Finset.card_le_card hs), div_mul_eq_mul_div,
    le_div_iff₀ (covol_pos b), sub_mul]
  have ho : 0 ≤ R - 2*(d+e) := by linarith
  have hi : R - 2*(d+e) ≤ R - 2*(a-c) := by linarith
  have hf := abs_pow_sub_pow_le (R - 2*(a-c)) (R - 2*(d+e)) r
  rw [abs_of_nonneg (ho.trans hi), abs_of_nonneg ho, max_eq_left hi,
    abs_of_nonneg (sub_nonneg.mpr hi), show R - 2*(a-c) - (R - 2*(d+e)) = K by unfold K; ring] at hf
  apply (sub_le_sub hR.2 hR'.1).trans
  apply (le_abs_self _).trans (hf.trans ?_)
  calc
    _ ≤ K*r*(2*R)^(r-1) := by have := ho.trans hi; gcongr; linarith
    _ ≤ _ := by rw [mul_pow]; nlinarith [pow_pos hp (r-1)]

/-- A cell may touch the boundary even if its lattice point lies outside the cube. -/
def touches (R : ℝ) (z : lattice b) : Prop :=
  ∃ x ∈ shift (closure (ZSpan.fundamentalDomain b)) (z : X r),
    (∀ i, x i ∈ Icc 0 R) ∧ ∃ i, x i = 0 ∨ x i = R

/-- Count all cells meeting an end face, including contacts along an edge or corner. -/
theorem boundary_cells :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ R : ℝ in atTop,
      ∃ s : Finset (lattice b), (∀ z, z ∈ s ↔ touches b R z) ∧ (s.card : ℝ) ≤ C * R^(r-1) := by
  obtain ⟨c,hc,hbd⟩ := coord_bound (ZSpan.fundamentalDomain_isBounded b).closure
  obtain ⟨C,hC,h⟩ := strip_bound b (show -(c+1) ≤ c by linarith)
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with R hR
  let t := points b R (-(c+1)) \ points b R c
  refine ⟨t.filter (touches b R), ?_,
    le_trans (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))) hR⟩
  intro z
  rw [Finset.mem_filter]
  refine ⟨And.right, fun hz => ⟨?_,hz⟩⟩
  obtain ⟨x,hx,hbox,i,hi⟩ := hz
  have hh := hbd (x - (z : X r)) hx
  simp only [PiLp.sub_apply] at hh
  rw [Finset.mem_sdiff, mem_points,mem_points]
  constructor
  · intro j
    exact ⟨by linarith [(hbox j).1,(hh j).2],by linarith [(hbox j).2,(hh j).1]⟩
  · intro hw
    rcases hi with hi | hi
    · linarith [(hw i).1,(hh i).1]
    · linarith [(hw i).2,(hh i).2]

/-- Every potentially missing or incomplete period lies in a strip of surface order. -/
theorem boundary_copies {m n : ℕ} {U : Set (X (n+r))} {B : Set (X n)}
    {P : Fin m → Set (X (n+r))} {c : ℝ} (h : Motif U B P c) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ R : ℝ in atTop,
      (((contained B P b R c \ block m b R (3*c)).card : ℕ) : ℝ) ≤ C * R^(r-1) := by
  obtain ⟨C,hC,hc⟩ := strip_bound b (show -c ≤ 3*c by linarith [h.pos])
  refine ⟨(m+1 : ℝ)*C, by positivity, ?_⟩
  filter_upwards [hc,eventually_gt_atTop (0 : ℝ)] with R hR hp
  have hi : contained B P b R c \ block m b R (3*c) ⊆
      Finset.univ ×ˢ (points b R (-c) \ points b R (3*c)) := by
    intro p hp
    rw [Finset.mem_sdiff, h.mem_contained, mem_block] at hp
    exact Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨h.outside hp.1,hp.2⟩⟩
  apply le_trans (Nat.cast_le.mpr (Finset.card_le_card hi))
  rw [Finset.card_product,Finset.card_univ,Fintype.card_fin,Nat.cast_mul,mul_assoc]
  exact mul_le_mul (by linarith) hR (by positivity) (by positivity)

end Packing.Periodic
