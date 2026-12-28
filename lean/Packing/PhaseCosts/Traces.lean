-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Packing.Core
public import Packing.PhaseCosts.Grazing

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
namespace Packing.PhaseCosts
open Classical Stability Stability.Radial Stability.Diagonal
variable {d : ℕ} {R τ M l : ℝ} {κ : Cutoffs} {f U : X d → ℝ}

/-- Zero longitudinal mode in the full lattice. -/
def flat (v : Stability.Lattice d) : Stability.Lattice (d+1) := Fin.cons 0 v

theorem tail_flat (v : Stability.Lattice d) : tailMode (flat v) = v := by
  ext i
  simp [flat,tailMode]

theorem flat_tail (p : Stability.Lattice (d+1)) (hp : p 0 = 0) :
    flat (tailMode p) = p := by
  ext i
  cases i using Fin.cases <;> simp [flat,tailMode,hp]

theorem flat_sq (R : ℝ) (v : Stability.Lattice d) :
    ‖wave R (flat v)‖^2 = ‖wave R v‖^2 := by
  rw [wave_sq,tail_flat]
  simp [wave,flat]

theorem disk_exists (d : ℕ) (hr : 0 < R) (ht : 0 ≤ τ) :
    ∃ S : Finset (Stability.Lattice d), ∀ i, i ∈ S ↔ ‖wave R i‖^2 < 1 - τ := by
  let S : Set (Stability.Lattice d) := {i | ‖wave R i‖^2 < 1 - τ}
  have hs : S.Finite := by
    refine (Set.finite_Icc (fun _ : Fin d => -⌈R⌉) (fun _ : Fin d => ⌈R⌉)).subset ?_
    intro p hp
    have hp' : ‖wave R p‖^2 < 1 - τ := hp
    have hcomp (i : Fin d) : -(⌈R⌉ : ℤ) ≤ p i ∧ p i ≤ ⌈R⌉ := by
      have h := (PiLp.norm_apply_le (wave R p) i).trans_lt
        (show ‖wave R p‖ < 1 by nlinarith)
      change ‖2 * Real.pi / R * (p i : ℝ)‖ < 1 at h
      rw [Real.norm_eq_abs,abs_mul,abs_of_pos (by positivity : 0 < 2 * Real.pi / R),
        div_mul_eq_mul_div, div_lt_iff₀ hr] at h
      have hc : |(p i : ℝ)| ≤ ↑⌈R⌉ := by
        nlinarith [Int.le_ceil R, Real.pi_gt_three,abs_nonneg (p i : ℝ)]
      exact_mod_cast (abs_le.mp hc)
    exact ⟨fun i => (hcomp i).1, fun i => (hcomp i).2⟩
  exact ⟨hs.toFinset,fun i => hs.mem_toFinset⟩

structure Disk (d : ℕ) (R τ : ℝ) where
  S : Finset (Stability.Lattice d)
  mem : ∀ i, i ∈ S ↔ ‖wave R i‖^2 < 1 - τ

namespace Disk
variable (D : Disk d R τ)

def b (i : D.S) := Real.sqrt (1 - ‖wave R i.val‖^2)
def p (κ : Cutoffs) (i : D.S) := κ.P (‖wave R i.val‖^2)

theorem b_pos (ht : 0 < τ) (i : D.S) : 0 < D.b i :=
  Real.sqrt_pos.mpr (by linarith [(D.mem i.val).mp i.property])

theorem b_sq (ht : 0 < τ) (i : D.S) : D.b i ^ 2 = 1 - ‖wave R i.val‖^2 :=
  Real.sq_sqrt (by linarith [(D.mem i.val).mp i.property])

theorem b_le (i : D.S) : D.b i ≤ 1 :=
  Real.sqrt_le_iff.mpr ⟨zero_le_one,by linarith [sq_nonneg ‖wave R i.val‖]⟩

theorem b_active (ht : 0 < τ) (k : Cutoffs) (i : D.S) (hi : D.p k i ≠ 0) :
    1/2 ≤ D.b i := by
  have h : ‖wave R i.val‖^2 < (3/8:ℝ)^2 :=
    lt_of_not_ge (fun he => hi (k.far _ he))
  nlinarith [D.b_sq ht i,D.b_pos ht i]

theorem size (hr : 1 ≤ R) (ht : 0 < τ) : (D.S.card:ℝ) ≤ 2^d * R^d := by
  have h := ball_card hr D.S 0 (by norm_num : (0:ℝ) ≤ 1) (by
    intro i hi
    rw [dist_zero_right]
    nlinarith [(D.mem i).mp hi])
  norm_num at h
  exact h

theorem inverse_trace (hr : 1 ≤ R) (hτ : R⁻¹ ≤ τ) :
    (∑ i : D.S, (D.b i)⁻¹) ≤ 8 * bandCost d * R^d := by
  change (∑ i ∈ D.S.attach, (Real.sqrt (1 - ‖wave R i.val‖^2))⁻¹) ≤ _
  rw [Finset.sum_attach D.S (fun i => (Real.sqrt (1 - ‖wave R i‖^2))⁻¹)]
  exact inner_sum hr hτ D.S (fun i hi => (D.mem i).mp hi)

theorem cutoff_trace (hr : 0 < R) (ht : τ < 1/4) (k : Cutoffs) :
    (∑ i : D.S, D.p k i ^ 2) = cutoffTrace (d+1) k R * R^d := by
  have hz (i : Stability.Lattice (d+1)) (hi : i ∉ D.S.image flat) : cutoffEntry k R i = 0 := by
    unfold cutoffEntry
    split
    · rename_i h
      have he := flat_tail i (h 0 rfl)
      have hn : tailMode i ∉ D.S := fun h' => hi (Finset.mem_image.mpr ⟨_,h',he⟩)
      have hsq := flat_sq R (tailMode i)
      rw [he] at hsq
      rw [k.far _ (by linarith [le_of_not_gt (mt (D.mem _).mpr hn)])]
      norm_num
    · rfl
  unfold cutoffTrace
  rw [Nat.add_sub_cancel,div_mul_cancel₀ _ (pow_ne_zero d hr.ne')]
  change _ = ∑' i : Stability.Lattice (d+1), cutoffEntry k R i
  rw [tsum_eq_sum hz,Finset.sum_image (Function.LeftInverse.injective tail_flat).injOn]
  change (∑ i ∈ D.S.attach, k.P (‖wave R i.val‖^2) ^ 2) = _
  rw [Finset.sum_attach D.S (fun i => k.P (‖wave R i‖^2)^2)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : ∀ j : Fin (d+1), j.val = 0 → flat i j = 0 := by
    intro j hj
    rw [show j = 0 from Fin.ext hj]
    simp [flat]
  rw [cutoffEntry,ite_eq_left he,flat_sq]

theorem free_trace (hr : 0 < R) (ht : 0 < τ) :
    (∑ i : D.S, D.b i) ≤ freeTrace (d+1) R * R^d := by
  obtain ⟨T,hT⟩ := disk_exists d hr (le_refl (0:ℝ))
  have hz (i : Stability.Lattice (d+1)) (hi : i ∉ T.image flat) : FreeTrace.height R i = 0 := by
    unfold FreeTrace.height
    split
    · rename_i h
      have he := flat_tail i (h 0 rfl)
      have hn : tailMode i ∉ T := fun h' => hi (Finset.mem_image.mpr ⟨_,h',he⟩)
      have hsq := flat_sq R (tailMode i)
      rw [he] at hsq
      exact Real.sqrt_eq_zero_of_nonpos (by linarith [le_of_not_gt (mt (hT _).mpr hn)])
    · rfl
  unfold freeTrace
  rw [Nat.add_sub_cancel,div_mul_cancel₀ _ (pow_ne_zero d hr.ne')]
  change _ ≤ ∑' i : Stability.Lattice (d+1), FreeTrace.height R i
  rw [tsum_eq_sum hz,Finset.sum_image (Function.LeftInverse.injective tail_flat).injOn]
  change (∑ i ∈ D.S.attach, Real.sqrt (1 - ‖wave R i.val‖^2)) ≤ _
  rw [Finset.sum_attach D.S (fun i => Real.sqrt (1 - ‖wave R i‖^2))]
  have hs : D.S ⊆ T := fun i hi => (hT i).mpr (by linarith [(D.mem i).mp hi])
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hs (fun i _ _ =>
    FreeTrace.height_nonneg R (flat i)))
  exact le_of_eq (Finset.sum_congr rfl fun i _ => by
    rw [FreeTrace.height_eq (by simp [flat]),flat_sq])

end Disk

end Packing.PhaseCosts
