-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Integrated differences of slices and global control by small axial translations.
module
public import Packing.Core
public import Packing.Boxes.Geometry

@[expose] public noncomputable section
open MeasureTheory Set Bornology Filter
open scoped Pointwise ENNReal Topology
namespace Packing.Boxes
variable {m : ℕ} {U : Set (X (m+1))} {v b k : ℝ}

open scoped symmDiff
variable {A : Frame m} {D : Sides m b} {Q l : ℝ}

def changeVol {d : ℕ} (F : Set (X d)) (z : X d) := vol (F ∆ shift F z)

def delta (A : Frame m) (U : Set (X (m+1))) (x y : ℝ) :=
  vol (slice A U x ∆ slice A U y)

lemma delta_nonneg (A : Frame m) (U : Set (X (m+1))) (x y : ℝ) :
    0 ≤ delta A U x y := ENNReal.toReal_nonneg

lemma delta_meas (ho : IsOpen U) (A : Frame m) :
    Measurable (fun z : ℝ × ℝ => delta A U z.1 z.2) := by
  let f := fun p : (ℝ × ℝ) × X m => coord A (p.1.1,p.2)
  let g := fun p : (ℝ × ℝ) × X m => coord A (p.1.2,p.2)
  have hm : MeasurableSet ((f ⁻¹' U) ∆ (g ⁻¹' U)) :=
    (ho.measurableSet.preimage (by unfold f; fun_prop)).symmDiff
      (ho.measurableSet.preimage (by unfold g; fun_prop))
  exact (measurable_measure_prodMk_left (ν := volume) hm).ennreal_toReal

lemma delta_integrableOn (ho : IsOpen U) (hb : IsBounded U) (A : Frame m) (x a c : ℝ) :
    IntegrableOn (delta A U x) (Ioc a c) := by
  have h := (slice_integral ho.measurableSet hb A).1
  have ht : IntegrableOn (fun y : ℝ => vol (slice A U x)) (Ioc a c) :=
    integrableOn_const measure_Ioc_lt_top.ne
  refine (ht.add h.integrableOn).mono'
    ((delta_meas ho A).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable ?_
  filter_upwards with y
  rw [Real.norm_eq_abs, abs_of_nonneg (delta_nonneg ..)]
  exact (measureReal_mono symmDiff_subset_union
    ((slice_bd hb A x).union (slice_bd hb A y)).measure_lt_top.ne).trans
      (measureReal_union_le _ _)

lemma shift_bd {d : ℕ} {F : Set (X d)} (hb : IsBounded F) (z : X d) :
    IsBounded (shift F z) :=
  ((isometry_add_right z).lipschitzWith.isBounded_image hb).subset
    (fun x hx => ⟨x-z,hx,sub_add_cancel x z⟩)

lemma changeVol_add {d : ℕ} {F : Set (X d)} (hb : IsBounded F) (z w : X d) :
    changeVol F (z+w) ≤ changeVol F z + changeVol F w := by
  have he : shift F z ∆ shift F (z+w) = (· + (-z)) ⁻¹' (F ∆ shift F w) := by
    ext x
    simp only [mem_symmDiff, shift, mem_ofPred_eq, mem_preimage, sub_eq_add_neg, neg_add, add_assoc]
  unfold changeVol vol
  apply (measureReal_symmDiff_le _ hb.measure_lt_top.ne (shift_bd hb z).measure_lt_top.ne).trans
  rw [he, Measure.real, Measure.real, measure_preimage_add_right]

lemma delta_integral (ho : IsOpen U) (hb : IsBounded U) (A : Frame m) (t : ℝ) :
    Integrable (fun x => delta A U x (x+t)) ∧
    (∫ x, delta A U x (x+t)) = changeVol U (coord A (-t,0)) := by
  let z := coord A (-t,0)
  have he (x : ℝ) : delta A U x (x+t) = vol (slice A (U ∆ shift U z) x) := by
    unfold delta
    congr 1
    ext y
    have hz : coord A (x,y) - z = coord A (x+t,y) := by
      unfold z
      rw [← map_sub]
      simp
    simp only [slice, mem_ofPred_eq, mem_symmDiff, shift, hz]
  simp_rw [he]
  exact slice_integral (ho.measurableSet.symmDiff
    (ho.measurableSet.preimage (continuous_id.sub continuous_const).measurable))
      ((hb.union (shift_bd hb z)).subset symmDiff_subset_union) A

/-- Translation control beyond unit scale, with integer cell length. -/
lemma changeVol_mul (hb : IsBounded U) (A : Frame m)
    (hq : ∀ t : ℝ, |t| ≤ 1 → changeVol U (coord A (t,0)) ≤ Q)
    (n : ℕ) (t : ℝ) (ht : |t| ≤ 1) :
    changeVol U (coord A (n*t,0)) ≤ n*Q := by
  induction n with
  | zero =>
    have h0 : shift U 0 = U := by ext; simp [shift]
    have he : coord A (0,0) = 0 := map_zero (coord A)
    simp [changeVol, he, h0, vol]
  | succ n ih =>
    have he : ((↑(n+1 : ℕ) : ℝ)*t,(0 : X m)) = (n*t,0) + (t,0) := by
      simp [add_mul]
    rw [he, map_add, Nat.cast_succ, add_mul, one_mul]
    exact (changeVol_add hb ..).trans (add_le_add ih (hq t ht))

def window (A : Frame m) (U : Set (X (m+1))) (l x : ℝ) :=
  ∫ t in Ioc (-l) l, delta A U x (x+t)

lemma window_nonneg (A : Frame m) (U : Set (X (m+1))) (l x : ℝ) :
    0 ≤ window A U l x := integral_nonneg fun _ => delta_nonneg ..

lemma window_dominates (ho : IsOpen U) (hb : IsBounded U) (A : Frame m)
    {a x : ℝ} (hl : 0 < l) (hx : x ∈ Ioc a (a+l)) :
    (∫ y in Ioc a (a+l), delta A U x y) ≤ window A U l x := by
  unfold window
  rw [← intervalIntegral.integral_of_le (show -l ≤ l by linarith),
    intervalIntegral.integral_comp_add_left, intervalIntegral.integral_of_le (by linarith)]
  apply setIntegral_mono_set (delta_integrableOn ho hb A x _ _) (Eventually.of_forall fun _ =>
    delta_nonneg ..)
  exact Eventually.of_forall fun y hy =>
    ⟨lt_of_le_of_lt (by linarith [hx.2]) hy.1, hy.2.trans (by linarith [hx.1])⟩

lemma window_bound (ho : IsOpen U) (hb : IsBounded U) (A : Frame m)
    (hq : ∀ t : ℝ, |t| ≤ 1 → changeVol U (coord A (t,0)) ≤ Q)
    {n : ℕ} (hn : 0 < (n : ℝ)) :
    Integrable (window A U n) ∧ (∫ x, window A U n x) ≤ 2*n*(n*Q) := by
  let J : Set ℝ := Ioc (-(n:ℝ)) n
  let f := fun x t : ℝ => delta A U x (x+t)
  have hf : Measurable (Function.uncurry f) := (delta_meas ho A).comp
    (measurable_fst.prodMk (measurable_fst.add measurable_snd))
  have hh : ∀ᵐ t ∂volume.restrict J, (∫ x, f x t) ≤ n*Q := by
    filter_upwards [ae_restrict_mem (show MeasurableSet J from measurableSet_Ioc)] with t ht
    rw [(delta_integral ho hb A t).2]
    have ht' : |(-t)/(n:ℝ)| ≤ 1 := by
      rw [abs_div, abs_neg, abs_of_pos hn, div_le_iff₀ hn, one_mul]
      exact abs_le.mpr ⟨ht.1.le,ht.2⟩
    simpa only [mul_div_cancel₀ _ hn.ne'] using changeVol_mul hb A hq n _ ht'
  have hc : Integrable (fun _ => (n:ℝ)*Q) (volume.restrict J) :=
    integrableOn_const measure_Ioc_lt_top.ne
  have hi : Integrable (Function.uncurry f) (volume.prod (volume.restrict J)) := by
    refine (integrable_prod_iff' hf.aestronglyMeasurable).mpr
      ⟨Eventually.of_forall fun t => (delta_integral ho hb A t).1, ?_⟩
    apply hc.mono' hf.stronglyMeasurable.norm.integral_prod_left'.aestronglyMeasurable
    filter_upwards [hh] with t ht
    have hnn : 0 ≤ ∫ x, delta A U x (x+t) := integral_nonneg fun x => delta_nonneg ..
    simp only [Function.uncurry_apply_pair, f, Real.norm_eq_abs, abs_of_nonneg (delta_nonneg ..),
      abs_of_nonneg hnn]
    exact ht
  refine ⟨hi.integral_prod_left, ?_⟩
  change (∫ x, ∫ t in J, f x t) ≤ _
  rw [integral_integral_swap hi]
  apply (integral_mono_ae hi.integral_prod_right hc hh).trans_eq
  rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by linarith)]
  ring

end Packing.Boxes
