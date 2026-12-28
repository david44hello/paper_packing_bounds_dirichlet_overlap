-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Packing.Torsion

@[expose] public noncomputable section
open MeasureTheory Filter Topology
open scoped ContDiff Function Pointwise

namespace Packing

private def scaleTest {d : ℕ} (k : ℝ) (u : X d → ℝ) : X d → ℝ :=
  fun x => u (k⁻¹ • x)

private lemma scaleTest_right_inv {d : ℕ} {k : ℝ} (hk : k ≠ 0)
    (u : X d → ℝ) :
    scaleTest k (scaleTest k⁻¹ u) = u := by
  funext x
  simp [scaleTest, smul_smul, hk]

private lemma inv_dilate_dilate {d : ℕ} {k : ℝ} (hk : k ≠ 0)
    (U : Set (X d)) :
    dilate k⁻¹ (dilate k U) = U := by
  simp [dilate, smul_smul, hk]

private lemma scaleTest_mem {d : ℕ} {U : Set (X d)} {k : ℝ}
    (hk : 0 < k) {u : X d → ℝ}
    (hu : u ∈ HeatDomain.testFunctions U) :
    scaleTest k u ∈ HeatDomain.testFunctions (dilate k U) := by
  change ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧ tsupport u ⊆ U at hu
  have hsupport :
      tsupport (scaleTest k u) ⊆
        (fun x : X d => k • x) '' tsupport u := by
    intro x hx
    refine ⟨k⁻¹ • x, ?_, ?_⟩
    · exact tsupport_comp_subset_preimage
        (f := fun y : X d => k⁻¹ • y) u (by fun_prop) hx
    · simp [smul_smul, hk.ne']
  have hcompact :
      IsCompact ((fun x : X d => k • x) '' tsupport u) :=
    (show IsCompact (tsupport u) from hu.2.1).image (by fun_prop)
  change ContDiff ℝ ∞ (scaleTest k u) ∧
    HasCompactSupport (scaleTest k u) ∧
    tsupport (scaleTest k u) ⊆ dilate k U
  refine ⟨?_, ?_, ?_⟩
  · exact hu.1.comp
      (show ContDiff ℝ ∞ (fun x : X d => k⁻¹ • x) by fun_prop)
  · exact hcompact.of_isClosed_subset (isClosed_tsupport _) hsupport
  · intro x hx
    obtain ⟨y, hy, hxy⟩ := hsupport hx
    exact ⟨y, hu.2.2 hy, hxy⟩

private lemma integral_defect_scaleTest {d : ℕ}
    (U : Set (X d)) (u : X d → ℝ) {k : ℝ} (hk : 0 < k) :
    (∫ x in dilate k U, (1 - scaleTest k u x) ^ 2) =
      k ^ d * (∫ x in U, (1 - u x) ^ 2) := by
  have hset : k⁻¹ • dilate k U = U := by
    change dilate k⁻¹ (dilate k U) = U
    exact inv_dilate_dilate hk.ne' U
  have h := Measure.setIntegral_comp_smul
    (volume : Measure (X d))
    (fun x : X d => (1 - u x) ^ 2)
    (dilate k U) (inv_ne_zero hk.ne')
  simpa [scaleTest, hset, inv_pow, X, HeatDomain.Space,
      abs_of_pos hk, abs_of_pos (pow_pos hk d), Units.smul_def,
      NNReal.smul_def, smul_eq_mul] using h

private lemma integral_rescale {d : ℕ} (f : X d → ℝ)
    {k : ℝ} (hk : 0 < k) :
    (∫ x, f (k⁻¹ • x)) = k ^ d * ∫ x, f x := by
  simpa [X, HeatDomain.Space, smul_eq_mul] using
    (Measure.integral_comp_inv_smul_of_nonneg
      (μ := (volume : Measure (X d))) f hk.le)

private lemma fderiv_scaleTest {d : ℕ} (k : ℝ) {u : X d → ℝ}
    (hu : ContDiff ℝ ∞ u) (x : X d) :
    fderiv ℝ (scaleTest k u) x =
      k⁻¹ • fderiv ℝ u (k⁻¹ • x) := by
  have hd : Differentiable ℝ u := hu.differentiable (by simp)
  have hc := (hd (k⁻¹ • x)).hasFDerivAt.comp x
    ((hasFDerivAt_id x).const_smul k⁻¹)
  calc
    fderiv ℝ (scaleTest k u) x =
        (fderiv ℝ u (k⁻¹ • x)).comp
          (k⁻¹ • ContinuousLinearMap.id ℝ (X d)) := by
      exact hc.fderiv
    _ = k⁻¹ • fderiv ℝ u (k⁻¹ • x) := by
      ext v
      simp

private lemma energy_scaleTest {d : ℕ} {U : Set (X d)} {k : ℝ}
    (hk : 0 < k) {u : X d → ℝ}
    (hu : u ∈ HeatDomain.testFunctions U) :
    HeatDomain.energy (scaleTest k u) =
      (k ^ d / k ^ 2) * HeatDomain.energy u := by
  change ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧ tsupport u ⊆ U at hu
  let g : X d → ℝ := fun x =>
    ∑ i : Fin d, (fderiv ℝ u x (EuclideanSpace.single i 1)) ^ 2
  have hpoint (x : X d) :
      (∑ i : Fin d,
        (fderiv ℝ (scaleTest k u) x (EuclideanSpace.single i 1)) ^ 2) =
        (k⁻¹) ^ 2 * g (k⁻¹ • x) := by
    rw [fderiv_scaleTest k hu.1 x]
    simp [g, smul_eq_mul, mul_pow, Finset.mul_sum]
  change
    (∫ x, ∑ i : Fin d,
      (fderiv ℝ (scaleTest k u) x (EuclideanSpace.single i 1)) ^ 2) =
      (k ^ d / k ^ 2) * ∫ x, g x
  simp_rw [hpoint]
  rw [integral_const_mul, integral_rescale g hk]
  simp only [inv_pow, div_eq_mul_inv]
  ring

private lemma cost_scaleTest {d : ℕ} {U : Set (X d)} {k : ℝ}
    (hk : 0 < k) {u : X d → ℝ}
    (hu : u ∈ HeatDomain.testFunctions U) :
    HeatDomain.cost (dilate k U) 1 (scaleTest k u) =
      k ^ d * HeatDomain.cost U (1 / k ^ 2) u := by
  unfold HeatDomain.cost
  rw [integral_defect_scaleTest U u hk, energy_scaleTest hk hu]
  ring

private lemma scale_energy_nonneg {d : ℕ} (u : X d → ℝ) :
    0 ≤ HeatDomain.energy u := by
  unfold HeatDomain.energy
  exact integral_nonneg fun x =>
    Finset.sum_nonneg fun i hi => sq_nonneg _

private lemma cost_nonneg {d : ℕ} (U : Set (X d)) {s : ℝ}
    (hs : 0 ≤ s) (u : X d → ℝ) :
    0 ≤ HeatDomain.cost U s u := by
  unfold HeatDomain.cost
  exact add_nonneg
    (integral_nonneg fun x => sq_nonneg (1 - u x))
    (mul_nonneg hs (scale_energy_nonneg u))

private lemma cost_values_nonempty {d : ℕ} (U : Set (X d)) (s : ℝ) :
    (HeatDomain.cost U s ''
      (HeatDomain.testFunctions U : Set (X d → ℝ))).Nonempty := by
  refine ⟨HeatDomain.cost U s 0, ?_⟩
  exact ⟨0, (HeatDomain.testFunctions U).zero_mem, rfl⟩

private lemma cost_values_bddBelow {d : ℕ} (U : Set (X d)) {s : ℝ}
    (hs : 0 ≤ s) :
    BddBelow (HeatDomain.cost U s ''
      (HeatDomain.testFunctions U : Set (X d → ℝ))) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  exact cost_nonneg U hs u

private lemma sInf_image_mul_pos (S : Set ℝ) {a : ℝ}
    (ha : 0 < a) (hne : S.Nonempty) (hbd : BddBelow S) :
    sInf ((fun t : ℝ => a * t) '' S) = a * sInf S := by
  have hne' : ((fun t : ℝ => a * t) '' S).Nonempty := by
    obtain ⟨t, ht⟩ := hne
    exact ⟨a * t, ⟨t, ht, rfl⟩⟩
  have hbd' : BddBelow ((fun t : ℝ => a * t) '' S) := by
    obtain ⟨b, hb⟩ := hbd
    refine ⟨a * b, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    exact mul_le_mul_of_nonneg_left (hb ht) ha.le
  apply le_antisymm
  · have h :
        sInf ((fun t : ℝ => a * t) '' S) / a ≤ sInf S := by
      apply le_csInf hne
      intro t ht
      apply (div_le_iff₀ ha).2
      have ht' : a * t ∈ ((fun t : ℝ => a * t) '' S) :=
        ⟨t, ht, rfl⟩
      simpa only [mul_comm] using (csInf_le hbd' ht')
    have h' := (div_le_iff₀ ha).1 h
    simpa only [mul_comm] using h'
  · apply le_csInf hne'
    rintro _ ⟨t, ht, rfl⟩
    exact mul_le_mul_of_nonneg_left (csInf_le hbd ht) ha.le

private lemma cost_image_dilate {d : ℕ} {U : Set (X d)} {k : ℝ}
    (hk : 0 < k) :
    HeatDomain.cost (dilate k U) 1 ''
        (HeatDomain.testFunctions (dilate k U) : Set (X d → ℝ)) =
      (fun t : ℝ => k ^ d * t) ''
        (HeatDomain.cost U (1 / k ^ 2) ''
          (HeatDomain.testFunctions U : Set (X d → ℝ))) := by
  ext z
  constructor
  · rintro ⟨v, hv, rfl⟩
    have hu : scaleTest k⁻¹ v ∈ HeatDomain.testFunctions U := by
      have hmem := scaleTest_mem (inv_pos.mpr hk) hv
      simpa only [inv_dilate_dilate hk.ne' U] using hmem
    refine ⟨HeatDomain.cost U (1 / k ^ 2) (scaleTest k⁻¹ v),
      ⟨scaleTest k⁻¹ v, hu, rfl⟩, ?_⟩
    have hcost := cost_scaleTest hk hu
    rw [scaleTest_right_inv hk.ne' v] at hcost
    exact hcost.symm
  · rintro ⟨y, ⟨u, hu, rfl⟩, rfl⟩
    exact ⟨scaleTest k u, scaleTest_mem hk hu, cost_scaleTest hk hu⟩

theorem loss_ratio_dilate {d : ℕ} {U : Set (X d)} (_ho : IsOpen U)
    (_hb : Bornology.IsBounded U) {k : ℝ} (hk : 0 < k) :
    loss (dilate k U) = k ^ d * HeatDomain.loss U (1 / k ^ 2) := by
  change
    sInf (HeatDomain.cost (dilate k U) 1 ''
      (HeatDomain.testFunctions (dilate k U) : Set (X d → ℝ))) =
    k ^ d * sInf (HeatDomain.cost U (1 / k ^ 2) ''
      (HeatDomain.testFunctions U : Set (X d → ℝ)))
  rw [cost_image_dilate hk]
  exact sInf_image_mul_pos _ (pow_pos hk d)
    (cost_values_nonempty U (1 / k ^ 2))
    (cost_values_bddBelow U (s := 1 / k ^ 2) (by positivity))


private lemma torsion_dilate_le {d : ℕ} (hd : 1 ≤ d) {U : Set (X d)}
    (ho : IsOpen U) (hb : Bornology.IsBounded U) {k : ℝ} (hk : 0 < k) :
    torsion (dilate k U) ≤ k^(d+2) * torsion U := by
  apply (torsion_bound_iff (U := dilate k U) hd (ho.smul₀ hk.ne') (hb.smul₀ k)
    (mul_nonneg (pow_pos hk _).le (torsion_nonneg U))).mpr
  intro v hv
  let u := scaleTest k⁻¹ v
  have hu : u ∈ HeatDomain.testFunctions U := by
    simpa only [inv_dilate_dilate hk.ne' U] using scaleTest_mem (inv_pos.mpr hk) hv
  have he : scaleTest k u = v := scaleTest_right_inv hk.ne' v
  have h := (torsion_bound_iff hd ho hb (torsion_nonneg U)).mp le_rfl u hu
  have hi : (∫ x, scaleTest k u x) = k^d * ∫ x, u x := integral_rescale u hk
  rw [← he, hi, energy_scaleTest hk hu, mul_pow, pow_add]
  calc
    _ ≤ (k^d)^2 * (torsion U * HeatDomain.energy u) :=
      mul_le_mul_of_nonneg_left h (sq_nonneg _)
    _ = _ := by field_simp

theorem torsion_dilate {d : ℕ} (hd : 1 ≤ d) {U : Set (X d)}
    (ho : IsOpen U) (hb : Bornology.IsBounded U) {k : ℝ} (hk : 0 < k) :
    torsion (dilate k U) = k^(d+2) * torsion U := by
  refine le_antisymm (torsion_dilate_le hd ho hb hk) ?_
  have h := torsion_dilate_le (U := dilate k U) hd (ho.smul₀ hk.ne')
    (hb.smul₀ k) (inv_pos.mpr hk)
  rw [inv_dilate_dilate hk.ne', inv_pow, le_inv_mul_iff₀ (pow_pos hk _)] at h
  exact h

end Packing
