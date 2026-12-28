-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Smooth maximum of two tests with energy bounded by their summed energies.
module
public import Packing.Core
public import Packing.Exterior.Translate
public import Packing.Exterior.IMS

@[expose] public noncomputable section
open MeasureTheory Set Metric Filter Topology
open scoped ContDiff ENNReal
namespace Packing.Exterior
open Stability
open Packing.Geometry
variable {d : ℕ} {P R : Set (X d)} {u v : X d → ℝ} {ε : ℝ}

def blend (ε a b : ℝ) := (1/2 : ℝ) * (a + b + Real.sqrt ((a-b)^2 + ε^2) - ε)

theorem blend_comm (ε a b : ℝ) : blend ε a b = blend ε b a := by
  unfold blend
  rw [sub_sq_comm,add_comm a]

theorem blend_bounds (hp : 0 < ε) {a b : ℝ} (h : a ≤ b) :
    a ≤ blend ε a b ∧ blend ε a b ≤ b ∧ b - ε/2 ≤ blend ε a b := by
  have hs := Real.sq_sqrt (show 0 ≤ (a-b)^2 + ε^2 by positivity)
  have hn := Real.sqrt_nonneg ((a-b)^2 + ε^2)
  have h₁ : ε ≤ Real.sqrt ((a-b)^2 + ε^2) := by
    nlinarith [sq_nonneg (a-b)]
  have h₂ : b-a ≤ Real.sqrt ((a-b)^2 + ε^2) := by nlinarith [sq_nonneg ε]
  have h₃ : Real.sqrt ((a-b)^2 + ε^2) ≤ b-a+ε := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h) hp.le]
  unfold blend
  exact ⟨by linarith,by linarith,by linarith⟩

theorem blend_err (hp : 0 < ε) (a b : ℝ) :
    (1-blend ε a b)^2 ≤ (1-a)^2 + (1-b)^2 := by
  wlog h : a ≤ b generalizing a b
  · rw [blend_comm, add_comm]
    exact this b a (le_of_not_ge h)
  obtain ⟨ha,hb,_⟩ := blend_bounds hp h
  rcases le_total (blend ε a b) 1 with hm|hm
  · nlinarith [sq_nonneg (1-b)]
  · nlinarith [sq_nonneg (1-a)]

theorem blend_err_zero (hp : 0 < ε) (a : ℝ) :
    (1-blend ε a 0)^2 ≤ (1-a)^2 + ε := by
  rcases le_total a 0 with h|h
  · obtain ⟨ha,hb,_⟩ := blend_bounds hp h
    nlinarith
  · rw [blend_comm]
    obtain ⟨ha,hb,hc⟩ := blend_bounds hp h
    nlinarith [mul_nonneg (sub_nonneg.mpr hb) (add_nonneg ha h)]

def merge (ε : ℝ) (u v : X d → ℝ) (x : X d) := blend ε (u x) (v x)

theorem merge_test (hp : 0 < ε) (hu : u ∈ HeatDomain.testFunctions P)
    (hv : v ∈ HeatDomain.testFunctions R) :
    merge ε u v ∈ HeatDomain.testFunctions (P ∪ R) := by
  have hs : Function.support (merge ε u v) ⊆ tsupport u ∪ tsupport v := by
    intro x hx
    by_contra h
    rw [mem_union, not_or] at h
    apply hx
    simp [merge,blend,image_eq_zero_of_notMem_tsupport h.1,image_eq_zero_of_notMem_tsupport h.2,
      Real.sqrt_sq hp.le]
  have ht := hu.2.1.union hv.2.1
  refine ⟨?_,HasCompactSupport.of_support_subset_isCompact ht hs,
    (closure_minimal hs ht.isClosed).trans (union_subset_union hu.2.2 hv.2.2)⟩
  have hq : ContDiff ℝ ∞ (fun x => (u x - v x)^2 + ε^2) :=
    ((hu.1.sub hv.1).pow 2).add contDiff_const
  exact contDiff_const.mul (((hu.1.add hv.1).add (hq.sqrt (fun x => by dsimp; positivity))).sub
    contDiff_const)

private theorem deriv_blend (hp : 0 < ε) (a b p q : ℝ) :
    ((1/2:ℝ) * (p+q + 1 / (2 * Real.sqrt ((a-b)^2 + ε^2)) * (2 * (a-b) * (p-q))))^2 ≤
      p^2 + q^2 := by
  let c := Real.sqrt ((a-b)^2 + ε^2)
  have hc : 0 < c := by unfold c; positivity
  have he : c^2 = (a-b)^2 + ε^2 := Real.sq_sqrt (by positivity)
  have hh : ((a-b)/c)^2 ≤ 1 := by
    rw [div_pow, div_le_iff₀ (by positivity), he]
    nlinarith [sq_nonneg ε]
  have hsq := mul_le_of_le_one_left (sq_nonneg (p-q)) hh
  rw [← mul_pow] at hsq
  rw [show 1 / (2 * Real.sqrt ((a-b)^2 + ε^2)) * (2 * (a-b) * (p-q)) = (a-b)/c * (p-q)
      from (show 1 / (2 * c) * (2 * (a-b) * (p-q)) = (a-b)/c * (p-q) by field_simp)]
  nlinarith only [hsq, sq_nonneg (p+q - (a-b)/c * (p-q))]

theorem merge_grad (hp : 0 < ε) (hu : u ∈ HeatDomain.testFunctions P)
    (hv : v ∈ HeatDomain.testFunctions R) (x : X d) :
    grad (merge ε u v) x ≤ grad u x + grad v x := by
  have ha := (hu.1.differentiable (by simp) x).hasFDerivAt
  have hb := (hv.1.differentiable (by simp) x).hasFDerivAt
  have hs := (((ha.sub hb).pow 2).add_const (ε^2)).sqrt
    (show (u x - v x)^2 + ε^2 ≠ 0 by positivity)
  have he : fderiv ℝ (merge ε u v) x = _ :=
    ((((ha.add hb).add hs).sub_const ε).const_smul ((1/2):ℝ)).fderiv
  unfold grad
  rw [← Finset.sum_add_distrib, he]
  refine Finset.sum_le_sum fun i _ => ?_
  simpa [smul_eq_mul, mul_add] using deriv_blend hp (u x) (v x) (fderiv ℝ u x (EuclideanSpace.single i 1))
    (fderiv ℝ v x (EuclideanSpace.single i 1))

theorem merge_density (hp : 0 < ε) (hu : u ∈ HeatDomain.testFunctions P)
    (hv : v ∈ HeatDomain.testFunctions R) (x : X d) :
    density (P ∪ R) (merge ε u v) x ≤
      density P u x + density R v x + (P ∪ R).indicator (fun _ => ε) x := by
  have he : err (P ∪ R) (merge ε u v) x ≤
      err P u x + err R v x + (P ∪ R).indicator (fun _ => ε) x := by
    unfold err
    by_cases hx : x ∈ P
    · rw [indicator_of_mem (mem_union_left _ hx), indicator_of_mem hx, indicator_of_mem (mem_union_left _ hx)]
      by_cases hy : x ∈ R
      · rw [indicator_of_mem hy]
        exact (blend_err hp _ _).trans (le_add_of_nonneg_right hp.le)
      · rw [indicator_of_notMem hy, add_zero, merge, test_zero hv hy]
        exact blend_err_zero hp _
    · rw [indicator_of_notMem hx, zero_add]
      by_cases hy : x ∈ R
      · rw [indicator_of_mem (mem_union_right _ hy), indicator_of_mem hy, indicator_of_mem (mem_union_right _ hy),
          merge, test_zero hu hx, blend_comm]
        exact blend_err_zero hp _
      · simp [hx,hy]
  unfold density
  linarith only [he,merge_grad hp hu hv x]

end Packing.Exterior
