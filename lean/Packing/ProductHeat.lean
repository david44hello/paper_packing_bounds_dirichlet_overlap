-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.20 - Product tests give subadditivity of normalized loss and the section 9 estimate.
module
public import Packing.Core
public import Packing.Base
public import Packing.Rescale
public import Packing.Boxes.Geometry
public import HeatDomain.Gain

@[expose] public noncomputable section
open MeasureTheory Bornology Filter Set Topology
open scoped ContDiff Function
namespace Packing.ProductHeat

open HeatDomain (testFunctions energy mass testGain recovered)
variable {d n r : ℕ} {B : Set (X n)} {R s q : ℝ}

/-! Split the Euclidean coordinates in exactly the order used in `productBox`. -/

private def pick (ι : Fin n → Fin d) : X d →L[ℝ] X n where
  toFun x := WithLp.toLp 2 fun i => x (ι i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i =>
    (EuclideanSpace.proj (ι i)).continuous)

private abbrev left (n r : ℕ) : X (n+r) →L[ℝ] X n := pick (Fin.castAdd r)
private abbrev right (n r : ℕ) : X (n+r) →L[ℝ] X r := pick (Fin.natAdd n)

private def splitMap (x : X (n+r)) : X n × X r := (left n r x, right n r x)

private theorem split_preserves :
    MeasurePreserving (splitMap (n := n) (r := r)) volume (volume.prod volume) := by
  have h₁ := volume_preserving_arrowCongr' (finSumFinEquiv (m := n) (n := r)).symm
    (MeasurableEquiv.refl ℝ) (MeasurePreserving.id _)
  have h₂ := volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin n ⊕ Fin r => ℝ)
  have h₃ := (PiLp.volume_preserving_toLp (Fin n)).prod (PiLp.volume_preserving_toLp (Fin r))
  exact h₃.comp (h₂.comp (h₁.comp (PiLp.volume_preserving_ofLp _)))

private theorem split_inj : Function.Injective (splitMap (n := n) (r := r)) := by
  intro x y h
  ext i
  refine Fin.addCases (motive := fun j => x j = y j) ?_ ?_ i
  · intro j
    exact congrArg (fun z : X n × X r => z.1 j) h
  · intro j
    exact congrArg (fun z : X n × X r => z.2 j) h

private def tensor (u : X n → ℝ) (v : X r → ℝ) : X (n+r) → ℝ :=
  (u ∘ left n r) * (v ∘ right n r)

private theorem integral_tensor (u : X n → ℝ) (v : X r → ℝ) :
    (∫ x, tensor u v x) = (∫ x, u x) * ∫ y, v y := by
  have h := split_preserves (n := n) (r := r)
  exact (h.integral_comp (h.measurable.measurableEmbedding split_inj)
    (fun z => u z.1 * v z.2)).trans (integral_prod_mul u v)

variable {u : X n → ℝ} {v : X r → ℝ}

private theorem tensor_mem (hb : IsBounded B)
    (hu : u ∈ testFunctions B) (hv : v ∈ testFunctions (cube r R)) :
    tensor u v ∈ testFunctions (productBox B r R) := by
  have hsub : tsupport (tensor u v) ⊆ splitMap ⁻¹' (tsupport u ×ˢ tsupport v) := by
    refine closure_minimal ?_ (((isClosed_tsupport u).prod (isClosed_tsupport v)).preimage
      ((left n r).continuous.prodMk (right n r).continuous))
    intro x hx
    change u (left n r x) * v (right n r x) ≠ 0 at hx
    exact ⟨subset_closure (left_ne_zero_of_mul hx), subset_closure (right_ne_zero_of_mul hx)⟩
  have ht : tsupport (tensor u v) ⊆ productBox B r R :=
    fun _ hx => ⟨hu.2.2 (hsub hx).1, hv.2.2 (hsub hx).2⟩
  refine ⟨(hu.1.comp (left n r).contDiff).mul (hv.1.comp (right n r).contDiff), ?_, ht⟩
  exact (box_bounded r hb R).isCompact_closure.of_isClosed_subset (isClosed_tsupport _)
    (ht.trans subset_closure)

private theorem mass_tensor (u : X n → ℝ) (v : X r → ℝ) :
    mass (tensor u v) = mass u * mass v := by
  change (∫ x, (u (left n r x) * v (right n r x)) ^ 2) = _
  simp_rw [mul_pow]
  exact integral_tensor (fun x => u x ^ 2) (fun y => v y ^ 2)

private theorem pick_apply (ι : Fin n → Fin d) (x : X d) (i : Fin n) :
    pick ι x i = x (ι i) := rfl

private theorem pick_single {ι : Fin n → Fin d} (hι : Function.Injective ι) (j : Fin n) :
    pick ι (EuclideanSpace.single (ι j) 1) = EuclideanSpace.single j 1 := by
  ext i
  simp only [pick_apply, PiLp.single_apply, hι.eq_iff]

private theorem pick_other {ι : Fin n → Fin d} {j : Fin d} (hι : ∀ i, ι i ≠ j) :
    pick ι (EuclideanSpace.single j 1) = 0 := by
  ext i
  rw [pick_apply, PiLp.single_apply, ite_eq_right (hι i)]
  rfl

private theorem diff_tensor (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (x z : X (n+r)) :
    fderiv ℝ (tensor u v) x z =
      u (left n r x) * fderiv ℝ v (right n r x) (right n r z) +
      v (right n r x) * fderiv ℝ u (left n r x) (left n r z) := by
  have h₁ := (hu.differentiable (by simp) (left n r x)).hasFDerivAt.comp x
    (left n r).hasFDerivAt
  have h₂ := (hv.differentiable (by simp) (right n r x)).hasFDerivAt.comp x
    (right n r).hasFDerivAt
  rw [tensor, (h₁.mul h₂).fderiv]
  rfl

private def partialSq (f : X d → ℝ) (i : Fin d) (x : X d) :=
  (fderiv ℝ f x (EuclideanSpace.single i 1)) ^ 2

private theorem energy_sum {U : Set (X d)} {f : X d → ℝ} (hf : f ∈ testFunctions U) :
    energy f = ∑ i, ∫ x, partialSq f i x := by
  refine integral_finsetSum _ fun i _ => ?_
  have hc : Continuous (partialSq f i) :=
    ((hf.1.continuous_fderiv (by simp)).clm_apply continuous_const).pow 2
  exact hc.integrable_of_hasCompactSupport
    ((hf.2.1.fderiv_apply ℝ (EuclideanSpace.single i 1)).comp_left
      (g := fun z : ℝ => z^2) (by norm_num))

private theorem cross_ne (i : Fin n) (j : Fin r) : Fin.castAdd r i ≠ Fin.natAdd n j := by
  intro h
  have he : i.val = n + j.val := congrArg Fin.val h
  omega

private theorem energy_tensor (hb : IsBounded B)
    (hu : u ∈ testFunctions B) (hv : v ∈ testFunctions (cube r R)) :
    energy (tensor u v) = energy u * mass v + mass u * energy v := by
  rw [energy_sum (tensor_mem hb hu hv), Fin.sum_univ_add, energy_sum hu, energy_sum hv,
    Finset.sum_mul, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    have h : partialSq (tensor u v) (Fin.castAdd r i) =
        tensor (partialSq u i) (fun y => v y ^ 2) := by
      funext x
      rw [partialSq, diff_tensor hu.1 hv.1, left, right,
        pick_single (Fin.castAdd_injective n r) i,
        pick_other (ι := Fin.natAdd n) (j := Fin.castAdd r i) (fun j => (cross_ne i j).symm),
        map_zero, mul_zero, zero_add, mul_comm, mul_pow]
      rfl
    rw [h, integral_tensor]
    rfl
  · refine Finset.sum_congr rfl fun i _ => ?_
    have h : partialSq (tensor u v) (Fin.natAdd n i) =
        tensor (fun x => u x ^ 2) (partialSq v i) := by
      funext x
      rw [partialSq, diff_tensor hu.1 hv.1, left, right,
        pick_single (Fin.natAdd_injective r n) i,
        pick_other (ι := Fin.castAdd r) (j := Fin.natAdd n i) (fun j => cross_ne j i),
        map_zero, mul_zero, add_zero, mul_pow]
      rfl
    rw [h, integral_tensor]
    rfl

/-! The coefficient of the quadratic term in the gain. -/

private def quad (s : ℝ) (u : X n → ℝ) := mass u + s * energy u

private theorem quad_nonneg (hs : 0 < s) (u : X n → ℝ) : 0 ≤ quad s u :=
  add_nonneg (integral_nonneg fun _ => sq_nonneg _) (mul_nonneg hs.le (energy_nonneg u))

private theorem gain_eq (s : ℝ) (u : X n → ℝ) :
    testGain s u = 2 * (∫ x, u x) - quad s u := by
  rw [testGain, quad, sub_add_eq_sub_sub]

private theorem gain_smul {u : X n → ℝ} (hu : ContDiff ℝ ∞ u) (s c : ℝ) :
    testGain s (c • u) = 2 * (c * ∫ x, u x) - c^2 * quad s u := by
  have hm : mass (c • u) = c^2 * mass u := by
    change (∫ x, (c * u x) ^ 2) = _
    simp_rw [mul_pow]
    exact integral_const_mul _ _
  have he : energy (c • u) = c^2 * energy u := by
    change (∫ x, ∑ i : Fin n, (fderiv ℝ (fun y => c * u y) x (EuclideanSpace.single i 1))^2) = _
    simp_rw [fun x => fderiv_const_mul (hu.differentiable (by simp) x) c]
    simp [energy, smul_eq_mul, mul_pow, ← Finset.mul_sum, integral_const_mul]
  have hi : (∫ x, (c • u) x) = c * ∫ x, u x := integral_const_mul _ _
  rw [testGain, hm, he, hi, quad]
  ring

private theorem quad_tensor (hb : IsBounded B)
    (hu : u ∈ testFunctions B) (hv : v ∈ testFunctions (cube r R)) :
    quad s (tensor u v) ≤ quad s u * quad s v := by
  unfold quad
  rw [mass_tensor, energy_tensor hb hu hv]
  linarith only [mul_nonneg (sq_nonneg s) (mul_nonneg (energy_nonneg u) (energy_nonneg v))]

private theorem normalizing_factor (hs : 0 < s) (hp : 0 < testGain s v) :
    ∃ c : ℝ, c * (∫ y, v y) = testGain s v ∧ c^2 * quad s v ≤ testGain s v := by
  let J := ∫ y, v y
  have he : testGain s v = 2 * J - quad s v := gain_eq _ _
  have hj : 0 < J := by linarith only [he, hp, quad_nonneg hs v]
  let c := testGain s v / J
  have hc : c * J = testGain s v := div_mul_cancel₀ _ hj.ne'
  refine ⟨c, hc, (mul_le_mul_iff_left₀ (sq_pos_of_pos hj)).mp ?_⟩
  calc
    c^2 * quad s v * J^2 = (c * J) * ((c * J) * quad s v) := by ring
    _ ≤ testGain s v * J^2 := by
      rw [hc]
      apply mul_le_mul_of_nonneg_left _ hp.le
      rw [he]
      linarith only [sq_nonneg (J - quad s v)]

/-- Normalizing just the cube factor gives the desired gain, without assuming that
either infimum is attained or that either test takes values in the unit interval. -/
private theorem gain_tensor_le (ho : IsOpen B) (hb : IsBounded B) (hs : 0 < s)
    (hu : u ∈ testFunctions B) (hv : v ∈ testFunctions (cube r R))
    (hp : 0 < testGain s v) :
    testGain s u * testGain s v ≤ recovered (productBox B r R) s := by
  obtain ⟨c, hc, hq⟩ := normalizing_factor hs hp
  have ht := tensor_mem hb hu hv
  refine le_trans ?_ (HeatDomain.testGain_le_recovered (box_open r ho R)
    (box_bounded r hb R).measure_lt_top.ne hs ((testFunctions _).smul_mem c ht))
  have h : c^2 * quad s (tensor u v) ≤ quad s u * testGain s v := calc
    _ ≤ c^2 * (quad s u * quad s v) :=
      mul_le_mul_of_nonneg_left (quad_tensor hb hu hv) (sq_nonneg _)
    _ = quad s u * (c^2 * quad s v) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hq (quad_nonneg hs u)
  rw [gain_smul ht.1, integral_tensor, gain_eq s u, sub_mul,
    show c * ((∫ x, u x) * ∫ y, v y) = (∫ x, u x) * testGain s v from
      (mul_left_comm c _ _).trans (congrArg _ hc), mul_assoc]
  exact sub_le_sub_left h _

private theorem recovered_nonneg {U : Set (X d)} (ho : IsOpen U) (hb : IsBounded U)
    (hs : 0 < s) : 0 ≤ recovered U s := by
  simpa [testGain, mass, energy] using HeatDomain.testGain_le_recovered ho
    hb.measure_lt_top.ne hs (testFunctions U).zero_mem

private theorem recovered_mul_le {U : Set (X d)} (ho : IsOpen U) (hb : IsBounded U)
    (hs : 0 < s) {M C : ℝ} (hm : 0 ≤ M) (hc : 0 ≤ C)
    (h : ∀ f ∈ testFunctions U, 0 < testGain s f → testGain s f * M ≤ C) :
    recovered U s * M ≤ C := by
  rcases hm.eq_or_lt with he|hp
  · rw [← he, mul_zero]
    exact hc
  rw [← le_div_iff₀ hp]
  refine HeatDomain.recovered_le_of_testGain_le ho hb.measure_lt_top.ne hs ?_
  intro f hf
  by_cases hpos : 0 < testGain s f
  · exact (le_div_iff₀ hp).mpr (h f hf hpos)
  exact (le_of_not_gt hpos).trans (div_nonneg hc hm)

/-- Resolvent recovery on a finite product box dominates the product of
the recoveries on the factors at the same time. -/
theorem recovered_product_le (ho : IsOpen B) (hb : IsBounded B) (hs : 0 < s) (r : ℕ) (R : ℝ) :
    recovered B s * recovered (cube r R) s ≤ recovered (productBox B r R) s := by
  have hc := recovered_nonneg (box_open r ho R) (box_bounded r hb R) hs
  refine recovered_mul_le ho hb hs
    (recovered_nonneg (cube_open r R) (cube_bounded r R) hs) hc ?_
  intro u hu hp
  rw [mul_comm]
  refine recovered_mul_le (cube_open r R) (cube_bounded r R) hs hp.le hc ?_
  intro v hv hq
  rw [mul_comm]
  exact gain_tensor_le ho hb hs hu hv hq

private theorem loss_nonneg (U : Set (X d)) (hs : 0 < s) : 0 ≤ HeatDomain.loss U s := by
  refine le_csInf ⟨_, 0, (testFunctions U).zero_mem, rfl⟩ ?_
  rintro _ ⟨u, _, rfl⟩
  exact HeatDomain.cost_nonneg U hs u

/-- The normalized loss is subadditive on the two factors. -/
theorem loss_ratio_product_le (ho : IsOpen B) (hb : IsBounded B) (hn : B.Nonempty)
    (hs : 0 < s) (r : ℕ) (hR : 0 < R) :
    HeatDomain.loss (productBox B r R) s / vol (productBox B r R) ≤
      HeatDomain.loss B s / vol B + HeatDomain.loss (cube r R) s / R^r := by
  have hv := vol_pos ho hb hn
  have hr := pow_pos hR r
  have h := recovered_product_le ho hb hs r R
  change (vol B - HeatDomain.loss B s) * (vol (cube r R) - HeatDomain.loss (cube r R) s) ≤
    vol (productBox B r R) - HeatDomain.loss (productBox B r R) s at h
  rw [cube_vol r hR, box_volume r ho hR] at h
  rw [box_volume r ho hR]
  field_simp
  linarith only [h, mul_nonneg (loss_nonneg B hs) (loss_nonneg (cube r R) hs)]

private theorem loss_le_cost {U : Set (X d)} {f : X d → ℝ}
    (hs : 0 < s) (hf : f ∈ testFunctions U) : HeatDomain.loss U s ≤ HeatDomain.cost U s f := by
  refine csInf_le ?_ ⟨f, hf, rfl⟩
  refine ⟨0, ?_⟩
  rintro _ ⟨v, _, rfl⟩
  exact HeatDomain.cost_nonneg U hs v

/-- For positive base dimension, the original time is at most four times
the time in the base deficit. Compare the variational costs before taking infima. -/
private theorem loss_compare (U : Set (X d)) (hs : 0 < s) {t : ℝ} (ht : s ≤ 4 * t) :
    HeatDomain.loss U s ≤ 4 * HeatDomain.loss U t := by
  rw [← div_le_iff₀' (by norm_num : (0 : ℝ) < 4)]
  refine le_csInf ⟨_, 0, (testFunctions U).zero_mem, rfl⟩ ?_
  rintro _ ⟨f, hf, rfl⟩
  apply (div_le_iff₀' (by norm_num : (0 : ℝ) < 4)).mpr
  refine (loss_le_cost hs hf).trans ?_
  have hi : 0 ≤ ∫ x in U, (1 - f x)^2 := integral_nonneg fun _ => sq_nonneg _
  unfold HeatDomain.cost
  linarith only [hi, mul_le_mul_of_nonneg_right ht (energy_nonneg f)]

private theorem zero_dim_loss {B : Set (X 0)} (hb : IsBounded B) (hn : B.Nonempty)
    (hs : 0 < s) : HeatDomain.loss B s = 0 := by
  obtain ⟨y, hy⟩ := hn
  have hall (x : X 0) : x ∈ B := by
    have he : x = y := by ext i; exact Fin.elim0 i
    exact he.symm ▸ hy
  have ht : (fun _ : X 0 => (1 : ℝ)) ∈ testFunctions B := by
    refine ⟨contDiff_const, ?_, fun x _ => hall x⟩
    exact hb.isCompact_closure.of_isClosed_subset (isClosed_tsupport _)
      (fun x _ => subset_closure (hall x))
  apply le_antisymm _ (loss_nonneg B hs)
  simpa [HeatDomain.cost, energy] using loss_le_cost hs ht

private theorem base_loss_le (ho : IsOpen B) (hb : IsBounded B) (hn : B.Nonempty) (hq : 0 < q) :
    HeatDomain.loss B (1 / q^2) / vol B ≤ 4 * baseDeficit B q := by
  by_cases hn0 : n = 0
  · subst n
    rw [zero_dim_loss hb hn (by positivity)]
    simp [baseDeficit]
  rw [baseDeficit, ite_eq_right hn0, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (vol_pos ho hb hn).le
  refine loss_compare B (by positivity) ?_
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn0
  field_simp
  linarith

/-- The cube term vanishes for every positive cube dimension, including one. -/
theorem cube_loss_limit (hr : 1 ≤ r) (hq : 0 < q) :
    Tendsto (fun R : ℝ => HeatDomain.loss (cube r R) (1 / q^2) / R^r) atTop (𝓝 0) := by
  have htop : Tendsto (fun R : ℝ => q * R) atTop atTop := tendsto_id.const_mul_atTop hq
  have hs : Tendsto (fun R : ℝ => 1 / (q*R)^2) atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · exact tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide)).comp htop)
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      exact div_pos one_pos (sq_pos_of_pos (mul_pos hq hR))
  apply ((loss_tends_zero hr (cube_open r 1) (cube_bounded r 1)
    (cube_nonempty r one_pos)).comp hs).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  have h₁ := loss_ratio_dilate (cube_open r 1) (cube_bounded r 1) (mul_pos hq hR)
  have h₂ := loss_ratio_dilate (cube_open r R) (cube_bounded r R) hq
  rw [cube_dilate r (mul_pos hq hR), mul_one, mul_pow] at h₁
  rw [cube_dilate r hq R] at h₂
  have he := mul_left_cancel₀ (pow_pos hq r).ne'
    (show q^r * (R^r * HeatDomain.loss (cube r 1) (1 / (q*R)^2)) =
      q^r * HeatDomain.loss (cube r R) (1 / q^2) by rw [← mul_assoc, ← h₁, h₂])
  exact (eq_div_iff (pow_pos hR r).ne').mpr ((mul_comm _ _).trans he)

/-- Section 9, lines 1746–1752. The absolute constant four works uniformly
in the splitting, and the proof needs only the positive cube dimension in `BaseHeat`. -/
theorem baseHeat (d : ℕ) : BaseHeat d := by
  refine ⟨4, by norm_num, ?_⟩
  intro n r h hr B ho hb hn q hq ε hε
  subst d
  filter_upwards [eventually_gt_atTop (0 : ℝ), (cube_loss_limit hr hq).eventually_lt_const hε]
    with R hR hc
  change loss (dilate q (productBox B r R)) / vol (dilate q (productBox B r R)) ≤ _
  rw [loss_ratio_dilate (box_open r ho R) (box_bounded r hb R) hq,
    Boxes.vol_scale _ hq, mul_div_mul_left _ _ (pow_pos hq _).ne']
  exact (loss_ratio_product_le ho hb hn (by positivity) r hR).trans
    (add_le_add (base_loss_le ho hb hn hq) hc.le)

end Packing.ProductHeat
