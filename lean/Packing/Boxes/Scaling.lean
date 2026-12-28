-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Rescale compact smooth trials and recover the closed count including ties.
module
public import Packing.Core
public import Packing.Boxes.Phase

@[expose] public noncomputable section
open MeasureTheory Set Bornology Filter
open scoped Pointwise ENNReal Topology
namespace Packing.Boxes
variable {m : ℕ} {U : Set (X (m+1))} {v b k : ℝ}

open HeatDomain
open scoped ContDiff
variable {d : ℕ} {V : Set (X d)} {u : X d → ℝ} {q : ℕ}

def rescale (k : ℝ) : (X d → ℝ) →ₗ[ℝ] (X d → ℝ) where
  toFun u x := u (k⁻¹ • x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma rescale_inj (hk : 0 < k) : Function.Injective (rescale (d := d) k) := by
  intro f g he
  ext x
  have h := congrFun he (k • x)
  change f (k⁻¹ • k • x) = g (k⁻¹ • k • x) at h
  simpa [hk.ne'] using h

lemma rescale_test (hk : 0 < k) (hu : u ∈ testFunctions V) :
    rescale k u ∈ testFunctions (dilate k V) := by
  obtain ⟨hc,hi,hs⟩ := hu
  have him := hi.isCompact.image (continuous_const_smul k)
  have ht : tsupport (rescale k u) ⊆ (fun x => k • x) '' tsupport u := by
    refine closure_minimal ?_ him.isClosed
    exact fun x hx => ⟨_, subset_closure (show k⁻¹ • x ∈ Function.support u from hx),
      smul_inv_smul₀ hk.ne' x⟩
  exact ⟨hc.comp (show ContDiff ℝ ∞ (fun x : X d => k⁻¹ • x) by fun_prop),
    him.of_isClosed_subset (isClosed_tsupport _) ht, ht.trans (image_mono hs)⟩

lemma rescale_energy (hk : 0 < k) (hc : ContDiff ℝ ∞ u) :
    energy (rescale k u) = (k⁻¹)^2 * (k^d * energy u) := by
  let f := fun x => ∑ i : Fin d, (fderiv ℝ u x (EuclideanSpace.single i 1))^2
  have he (x : X d) (v : X d) : fderiv ℝ (rescale k u) x v =
      k⁻¹ * fderiv ℝ u (k⁻¹ • x) v := by
    have h := ((hc.differentiable (by simp) (k⁻¹ • x)).hasFDerivAt).comp x
      ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul k⁻¹)
    change fderiv ℝ (u ∘ fun y => k⁻¹ • y) x v = _
    rw [h.fderiv]
    simp
  have h := Measure.integral_comp_inv_smul_of_nonneg volume f hk.le
  rw [finrank_euclideanSpace_fin,smul_eq_mul] at h
  unfold energy
  simp_rw [he, mul_pow, ← Finset.mul_sum]
  rw [integral_const_mul]
  exact congrArg ((k⁻¹)^2 * ·) h

lemma rescale_mass (hk : 0 < k) (u : X d → ℝ) :
    mass (rescale k u) = k^d * mass u := by
  have h := Measure.integral_comp_inv_smul_of_nonneg volume (fun x => (u x)^2) hk.le
  rw [finrank_euclideanSpace_fin,smul_eq_mul] at h
  exact h

lemma rescale_strict (ho : IsOpen U) (hne : U.Nonempty) (hk : 0 < k)
    {i : ℕ} (hi : eigenvalue U i < k^2) : eigenvalue (dilate k U) i < 1 := by
  obtain ⟨a,⟨V,hV,hr,hE⟩,ha⟩ := exists_lt_of_csInf_lt
    (tests_available (by omega) ho hne i) hi
  have hm : a / k^2 ∈ dirichletUpperBounds (dilate k U) i := by
    refine ⟨V.map (rescale k), ?_, ?_, ?_⟩
    · rintro _ ⟨f,hf,rfl⟩
      exact rescale_test hk (hV hf)
    · exact (Submodule.equivMapOfInjective _ (rescale_inj hk) V).finrank_eq.symm.trans hr
    · rintro _ ⟨f,hf,rfl⟩
      rw [rescale_energy hk (hV hf).1, rescale_mass hk]
      apply (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hE f hf) (pow_pos hk (m+1)).le)
        (sq_nonneg k⁻¹)).trans_eq
      rw [inv_pow, div_eq_mul_inv]
      ring
  exact lt_of_le_of_lt (csInf_le (show BddBelow (dirichletUpperBounds (dilate k U) i)
    from ⟨0, fun _ hh => bound_nonneg hh⟩) hm) ((div_lt_one (by positivity)).mpr ha)

lemma ncard_Iio (i : ℕ) : (Iio i).ncard = i := by
  rw [← Finset.coe_range, Set.ncard_coe_finset, Finset.card_range]

lemma strict_count (ho : IsOpen U) (hne : U.Nonempty) (hk : 0 < k) {r : ℝ} (hr : k < r) :
    Strict (dilate r U) (count U (k^2)) := by
  intro i hi
  apply rescale_strict ho hne (hk.trans hr)
  apply lt_of_le_of_lt _ (pow_lt_pow_left₀ hr hk.le (by decide : 2 ≠ 0))
  by_contra! hh
  rw [count, ite_eq_right hne.ne_empty] at hi
  have hsub : {j | eigenvalue U j ≤ k^2} ⊆ Iio i := by
    intro j hj
    exact lt_of_not_ge fun hij =>
      (not_lt_of_ge hj) (hh.trans_le (eigenvalue_monotone (by omega) ho hne hij))
  exact (not_le_of_gt hi) ((Set.ncard_le_ncard hsub (Set.finite_Iio _)).trans_eq (ncard_Iio i))

lemma Strict.le_N (hq : Strict U q) (ho : IsOpen U) (hb : IsBounded U) (hne : U.Nonempty) :
    (q : ℝ) ≤ N U 1 := by
  have hsub : Iio q ⊆ {i | eigenvalue U i ≤ 1} := fun i hi => (hq i hi).le
  have hf := LowModes.finite_low _ (eigenvalue_atTop (by omega) ho hne hb.measure_lt_top.ne)
  rw [N, count, ite_eq_right hne.ne_empty, Nat.cast_le]
  exact (ncard_Iio q).symm.le.trans (Set.ncard_le_ncard hsub hf)

/-- A unit-frequency estimate for all strict ranks suffices. -/
def UnitBound (m : ℕ) (v : ℝ) : Prop :=
  ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ {b : ℝ}, K ≤ b → ∀ D : Sides m b,
    ∀ (U : Set (X (m+1))) (A : Frame m), Layout U v A D → ∀ q, Strict U q →
      c*axial A U*D.H ≤ L (m+1)*vol U - q

lemma bound_of_unit (h : ∀ m : ℕ, 2 ≤ m → ∀ v : ℝ, 0 < v → UnitBound m v) : Bound := by
  intro m hm v hv
  obtain ⟨c,K,hc,hK,hh⟩ := h m hm v hv
  refine ⟨c,K,hc,hK,?_⟩
  rintro U b k ⟨A,D,hl⟩ hk hb
  have hb' := D.pos
  have hcont : ContinuousAt (fun r : ℝ => c*vol U*r^(m+1)/(r*b)) k := by
    exact ContinuousAt.div (by fun_prop) (by fun_prop) (mul_pos hk hb').ne'
  apply le_of_tendsto_of_tendsto hcont.continuousWithinAt
    (show Tendsto (fun r : ℝ => L (m+1)*vol U*r^(m+1)-N U (k^2)) (𝓝[>] k)
      (𝓝 (L (m+1)*vol U*k^(m+1)-N U (k^2))) from
      (show Continuous (fun r : ℝ => L (m+1)*vol U*r^(m+1)-N U (k^2)) by
        fun_prop).continuousWithinAt)
  filter_upwards [self_mem_nhdsWithin] with r (hr : k < r)
  have hr' := hk.trans hr
  have hs := hl.scale hr'
  have hq := hh (hb.trans (mul_le_mul_of_nonneg_right hr.le hb'.le)) _ _ _ hs _
    (strict_count hl.op hl.ne hk hr)
  calc
    _ = c*vol (dilate r U)/(r*b) := by rw [vol_scale U hr']; ring
    _ ≤ c*axial A (dilate r U)*(D.scale hr').H := by
      apply (div_le_iff₀ (mul_pos hr' hb')).mpr
      apply (mul_le_mul_of_nonneg_left hs.upper hc.le).trans_eq
      rw [Sides.size_eq]
      ring
    _ ≤ _ := by rw [vol_scale U hr'] at hq; unfold N; linarith only [hq]

end Packing.Boxes
