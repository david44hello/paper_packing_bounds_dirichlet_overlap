-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Packing.Core

@[expose] public noncomputable section
open MeasureTheory Filter Topology
open scoped Pointwise ContDiff
namespace Packing

private def dilationLinearEquiv {d : ℕ} (k : ℝ) (hk : k ≠ 0) :
    (X d → ℝ) ≃ₗ[ℝ] (X d → ℝ) where
  toFun u x := u (k⁻¹ • x)
  invFun u x := u (k • x)
  left_inv u := by
    funext x
    change u (k⁻¹ • (k • x)) = u x
    simp [smul_smul, hk]
  right_inv u := by
    funext x
    change u (k • (k⁻¹ • x)) = u x
    simp [smul_smul, hk]
  map_add' u v := rfl
  map_smul' a u := rfl

private theorem dilationLinearEquiv_mem_testFunctions {d : ℕ}
    {U : Set (X d)} {k : ℝ} (hk : k ≠ 0) {u : X d → ℝ}
    (hu : u ∈ HeatDomain.testFunctions U) :
    dilationLinearEquiv k hk u ∈ HeatDomain.testFunctions (dilate k U) := by
  rcases hu with ⟨hcont, hcompact, hsupp⟩
  have hcompact' : IsCompact (tsupport u) := hcompact
  have hscale : Continuous (fun x : X d => k • x) :=
    continuous_id.const_smul k
  have hs :
      tsupport (dilationLinearEquiv k hk u) ⊆
        (fun x : X d => k • x) '' tsupport u := by
    apply closure_minimal
    · intro x hx
      refine ⟨k⁻¹ • x, ?_, ?_⟩
      · apply subset_closure
        change u (k⁻¹ • x) ≠ 0
        exact hx
      · simp [smul_smul, hk]
    · exact (hcompact'.image hscale).isClosed
  refine ⟨?_, ?_, ?_⟩
  · change ContDiff ℝ ∞ (fun x : X d => u (k⁻¹ • x))
    exact hcont.comp (contDiff_id.const_smul k⁻¹)
  · exact (hcompact'.image hscale).of_isClosed_subset isClosed_closure hs
  · intro x hx
    rcases hs hx with ⟨y, hy, hxy⟩
    exact ⟨y, hsupp hy, hxy⟩

private theorem mass_dilation {d : ℕ} {k : ℝ}
    (hk : 0 < k) (u : X d → ℝ) :
    HeatDomain.mass (dilationLinearEquiv k (ne_of_gt hk) u) =
      k ^ d * HeatDomain.mass u := by
  change (∫ x : X d, (u (k⁻¹ • x)) ^ 2) =
    k ^ d * (∫ x : X d, (u x) ^ 2)
  simpa [X, HeatDomain.Space, smul_eq_mul] using
    MeasureTheory.Measure.integral_comp_inv_smul_of_nonneg
      (volume : Measure (X d)) (fun x : X d => (u x) ^ 2) hk.le

private theorem fderiv_comp_inv_smul {d : ℕ} {u : X d → ℝ}
    (hu : ContDiff ℝ ∞ u) (k : ℝ) (x v : X d) :
    fderiv ℝ (fun y : X d => u (k⁻¹ • y)) x v =
      k⁻¹ * fderiv ℝ u (k⁻¹ • x) v := by
  have hu' : HasFDerivAt u (fderiv ℝ u (k⁻¹ • x)) (k⁻¹ • x) :=
    (hu.differentiable (by simp)).differentiableAt.hasFDerivAt
  have hs : HasFDerivAt (fun y : X d => k⁻¹ • y)
      (k⁻¹ • ContinuousLinearMap.id ℝ (X d)) x :=
    (hasFDerivAt_id x).const_smul k⁻¹
  simpa [Function.comp_def, smul_eq_mul] using
    congrArg (fun A : X d →L[ℝ] ℝ => A v) (hu'.comp x hs).fderiv

private theorem energy_dilation {d : ℕ} {k : ℝ}
    (hk : 0 < k) {u : X d → ℝ} (hu : ContDiff ℝ ∞ u) :
    HeatDomain.energy (dilationLinearEquiv k (ne_of_gt hk) u) =
      (k ^ d / k ^ 2) * HeatDomain.energy u := by
  change (∫ x : X d,
      ∑ i : Fin d,
        (fderiv ℝ (fun y : X d => u (k⁻¹ • y)) x
          (EuclideanSpace.single i 1)) ^ 2) =
    (k ^ d / k ^ 2) * HeatDomain.energy u
  calc
    _ = (k⁻¹) ^ 2 *
        (∫ x : X d, ∑ i : Fin d,
          (fderiv ℝ u (k⁻¹ • x) (EuclideanSpace.single i 1)) ^ 2) := by
      simp_rw [fderiv_comp_inv_smul hu k, mul_pow, ← Finset.mul_sum]
      rw [integral_const_mul]
    _ = (k⁻¹) ^ 2 * (k ^ d * HeatDomain.energy u) := by
      congr 1
      simpa [X, HeatDomain.Space, HeatDomain.energy, smul_eq_mul] using
        MeasureTheory.Measure.integral_comp_inv_smul_of_nonneg
          (volume : Measure (X d))
          (fun x : X d => ∑ i : Fin d,
            (fderiv ℝ u x (EuclideanSpace.single i 1)) ^ 2)
          hk.le
    _ = (k ^ d / k ^ 2) * HeatDomain.energy u := by
      simp only [div_eq_mul_inv, inv_pow]
      ring

private theorem dilate_inv_dilate {d : ℕ} (U : Set (X d))
    {k : ℝ} (hk : k ≠ 0) :
    dilate k⁻¹ (dilate k U) = U := by
  ext x
  constructor
  · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
    simpa [smul_smul, hk] using hz
  · intro hx
    refine ⟨k • x, ⟨x, hx, rfl⟩, ?_⟩
    simp [smul_smul, hk]

private theorem dirichletUpperBounds_dilate_mem {d : ℕ}
    {U : Set (X d)} {k a : ℝ} (hk : 0 < k) (j : ℕ)
    (ha : a ∈ HeatDomain.dirichletUpperBounds U j) :
    a / k ^ 2 ∈ HeatDomain.dirichletUpperBounds (dilate k U) j := by
  rcases ha with ⟨V, hV, hdim, hbound⟩
  let e := dilationLinearEquiv (d := d) k (ne_of_gt hk)
  refine ⟨V.map e.toLinearMap, ?_, ?_, ?_⟩
  · intro u hu
    rcases Submodule.mem_map.mp hu with ⟨v, hv, rfl⟩
    exact dilationLinearEquiv_mem_testFunctions (ne_of_gt hk) (hV hv)
  · exact (e.finrank_map_eq V).trans hdim
  · intro u hu
    rcases Submodule.mem_map.mp hu with ⟨v, hv, rfl⟩
    have hv_cont : ContDiff ℝ ∞ v := (hV hv).1
    change HeatDomain.energy (dilationLinearEquiv k (ne_of_gt hk) v) ≤
      (a / k ^ 2) *
        HeatDomain.mass (dilationLinearEquiv k (ne_of_gt hk) v)
    rw [energy_dilation hk hv_cont, mass_dilation hk v]
    calc
      (k ^ d / k ^ 2) * HeatDomain.energy v
          ≤ (k ^ d / k ^ 2) * (a * HeatDomain.mass v) :=
        mul_le_mul_of_nonneg_left (hbound v hv)
          (div_nonneg (pow_nonneg hk.le _) (sq_nonneg k))
      _ = (a / k ^ 2) * (k ^ d * HeatDomain.mass v) := by
        simp only [div_eq_mul_inv]
        ring

private theorem dirichletUpperBounds_dilate_scale {d : ℕ}
    {U : Set (X d)} {k : ℝ} (hk : 0 < k) (j : ℕ) :
    HeatDomain.dirichletUpperBounds U j =
      (k ^ 2) • HeatDomain.dirichletUpperBounds (dilate k U) j := by
  change HeatDomain.dirichletUpperBounds U j =
    (fun a : ℝ => k ^ 2 * a) ''
      HeatDomain.dirichletUpperBounds (dilate k U) j
  ext a
  constructor
  · intro ha
    refine ⟨a / k ^ 2, dirichletUpperBounds_dilate_mem hk j ha, ?_⟩
    field_simp [ne_of_gt hk]
  · rintro ⟨a, ha, rfl⟩
    have h :=
      dirichletUpperBounds_dilate_mem
        (U := dilate k U) (inv_pos.mpr hk) j ha
    rw [dilate_inv_dilate U (ne_of_gt hk)] at h
    simpa only [inv_pow, div_inv_eq_mul, mul_comm] using h

private theorem eigenvalue_dilate_scale {d : ℕ} (_hd : 1 ≤ d)
    {U : Set (X d)} (_ho : IsOpen U) (_hb : Bornology.IsBounded U)
    {k : ℝ} (hk : 0 < k) (j : ℕ) :
    k ^ 2 * HeatDomain.eigenvalue (dilate k U) j =
      HeatDomain.eigenvalue U j := by
  change k ^ 2 *
      sInf (HeatDomain.dirichletUpperBounds (dilate k U) j) =
    sInf (HeatDomain.dirichletUpperBounds U j)
  rw [dirichletUpperBounds_dilate_scale (U := U) hk j]
  exact
    (Real.sInf_smul_of_nonneg (sq_nonneg k)
      (HeatDomain.dirichletUpperBounds (dilate k U) j)).symm

theorem count_dilate {d : ℕ} (hd : 1 ≤ d) {U : Set (X d)} (ho : IsOpen U)
    (hb : Bornology.IsBounded U) {k : ℝ} (hk : 0 < k) (E : ℝ) :
    N (dilate k U) E = N U (k^2 * E) := by
  classical
  have hempty : dilate k U = ∅ ↔ U = ∅ := by
    simp [dilate]
  have hlevels :
      {j : ℕ | HeatDomain.eigenvalue (dilate k U) j ≤ E} =
        {j : ℕ | HeatDomain.eigenvalue U j ≤ k ^ 2 * E} := by
    apply Set.ext
    intro j
    change HeatDomain.eigenvalue (dilate k U) j ≤ E ↔
      HeatDomain.eigenvalue U j ≤ k ^ 2 * E
    rw [← eigenvalue_dilate_scale hd ho hb hk j]
    constructor
    · intro h
      exact mul_le_mul_of_nonneg_left h (sq_nonneg k)
    · intro h
      by_contra hnot
      exact (not_lt_of_ge h)
        (mul_lt_mul_of_pos_left (lt_of_not_ge hnot) (pow_pos hk 2))
  simp only [N, HeatDomain.count, hempty, hlevels]

end Packing
