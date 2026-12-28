-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Slab bounds uniform in the two base energies, including the planar case.
module
public import Packing.Core
public import Packing.Product.Angular

@[expose] public noncomputable section
open MeasureTheory Set
open scoped RealInnerProductSpace
namespace Packing.Product

variable {n r : ℕ} {t e a b z B : ℝ}

def slab (r : ℕ) [NeZero r] (t a c z : ℝ) :=
  {p : X r | p ∈ shellSet t a r ∧ |p 0 - c| ≤ 5*z}

theorem slab_meas (r : ℕ) [NeZero r] (t a c z : ℝ) : MeasurableSet (slab r t a c z) := by
  have h : MeasurableSet {p : X r | |p 0 - c| ≤ 5*z} :=
    measurableSet_le (by fun_prop : Measurable fun p : X r => |p 0-c|) measurable_const
  exact (shell_meas t a r).inter h

theorem slice_measure {Y : Type*} [MeasureSpace Y] [SigmaFinite (volume : Measure Y)]
    {S : Set (ℝ × Y)} {I : Set ℝ} (hm : MeasurableSet S) (hi : MeasurableSet I)
    (hp : ∀ x y, (x,y) ∈ S → x ∈ I) {d c : ℝ} (hc : 0 ≤ c)
    (hd : volume I ≤ ENNReal.ofReal d)
    (hs : ∀ x, volume (Prod.mk x ⁻¹' S) ≤ ENNReal.ofReal c) :
    volume S ≤ ENNReal.ofReal (c*d) := by
  change (volume.prod volume) S ≤ _
  rw [Measure.prod_apply hm, ENNReal.ofReal_mul hc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hd bot_le)
  rw [← lintegral_indicator_const hi]
  apply lintegral_mono
  intro x
  by_cases h : x ∈ I
  · rw [indicator_of_mem h]
    exact hs x
  change volume (Prod.mk x ⁻¹' S) ≤ _
  rw [indicator_of_notMem h, show Prod.mk x ⁻¹' S = ∅ from
    eq_empty_of_forall_notMem fun y hy => h (hp x y hy), measure_empty]

theorem split_preserving (r : ℕ) :
    MeasurePreserving (fun p : X (r+1) =>
      (p 0, (WithLp.toLp 2 (fun j : Fin r => p j.succ) : X r))) volume volume := by
  have h := (volume_preserving_piFinSuccAbove (fun _ : Fin (r+1) => ℝ) 0).comp
    (PiLp.volume_preserving_ofLp _)
  have h2 := ((MeasurePreserving.id (volume : Measure ℝ)).prod
    (PiLp.volume_preserving_toLp (Fin r))).comp h
  convert h2 using 1
  ext p <;> simp [MeasurableEquiv.piFinSuccAbove, Fin.tail]

theorem split_norm (p : X (r+1)) :
    ‖p‖^2 = (p 0)^2 + ‖(WithLp.toLp 2 (fun j : Fin r => p j.succ) : X r)‖^2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
  simp [sq_abs]

theorem slab_high (hr : 2 ≤ r) (ht : 0 < t) (ht' : t < 1/32) (ha : 0 ≤ a)
    (c : ℝ) (_hz : 0 < z) :
    volume (slab (r+1) t a c z) ≤ ENNReal.ofReal (10 * shellConstant r * t * z) := by
  let S := {q : ℝ × X r | |q.1-c| ≤ 5*z ∧
      1-5*t ≤ ‖q.2‖^2 + (a + q.1^2) ∧ ‖q.2‖^2 + (a+q.1^2) ≤ 1+8*t}
  have hm : MeasurableSet S := by
    change MeasurableSet (((fun q : ℝ × X r => |q.1-c|) ⁻¹' Iic (5*z)) ∩
      ((fun q : ℝ × X r => ‖q.2‖^2 + (a+q.1^2)) ⁻¹' Icc (1-5*t) (1+8*t)))
    exact (measurableSet_Iic.preimage (by fun_prop)).inter
      (measurableSet_Icc.preimage (by fun_prop))
  have hvol : volume (slab (r+1) t a c z) = volume S := by
    refine Eq.trans (congrArg volume ?_) ((split_preserving r).measure_preimage hm.nullMeasurableSet)
    ext p
    simp only [slab, shellSet, mem_ofPred_eq, S, mem_preimage, split_norm]
    rw [and_comm]
    ring_nf
  rw [hvol, show 10 * shellConstant r * t * z = shellConstant r * t * (10*z) by ring]
  refine slice_measure hm (I := Icc (c-5*z) (c+5*z)) measurableSet_Icc
    (fun x y h => ?_) (mul_pos (shellConstant_pos _ hr) ht).le ?_ (fun x => ?_)
  · have hx : |x-c| ≤ 5*z := h.1
    rw [abs_le] at hx
    exact ⟨by linarith, by linarith⟩
  · rw [Real.volume_Icc]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  · let U := shellSet t (a + x^2) r
    refine (measure_mono (show Prod.mk x ⁻¹' S ⊆ U from fun _ h => h.2)).trans ?_
    rw [← ENNReal.ofReal_toReal (shell_bounded r t (a+x^2)).measure_lt_top.ne]
    exact ENNReal.ofReal_le_ofReal (shell_upper hr ht ht' (by positivity))


def squareBand (a b : ℝ) := {x : ℝ | a ≤ x^2 ∧ x^2 ≤ b}

theorem squareBand_meas (a b : ℝ) : MeasurableSet (squareBand a b) :=
  measurableSet_Icc.preimage (by fun_prop : Measurable fun x : ℝ => x^2)

theorem squareBand_vol (a b : ℝ) :
    volume (squareBand a b) ≤ ENNReal.ofReal (2 * (Real.sqrt b - Real.sqrt a)) := by
  have incl : squareBand a b ⊆ Icc (Real.sqrt a) (Real.sqrt b) ∪
      Icc (-Real.sqrt b) (-Real.sqrt a) := by
    intro x hx
    have hu : |x| ≤ Real.sqrt b := Real.le_sqrt_of_sq_le (by rw [sq_abs]; exact hx.2)
    have hl : Real.sqrt a ≤ |x| := Real.sqrt_le_iff.mpr ⟨abs_nonneg _, by rw [sq_abs]; exact hx.1⟩
    rcases le_or_gt 0 x with h|h
    · rw [abs_of_nonneg h] at hl hu
      exact Or.inl ⟨hl, hu⟩
    · rw [abs_of_neg h] at hl hu
      exact Or.inr ⟨by linarith, by linarith⟩
  refine (measure_mono incl).trans ((measure_union_le _ _).trans ?_)
  rw [Real.volume_Icc, Real.volume_Icc, neg_sub_neg, ← two_mul,
    ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
  norm_num

theorem squareBand_short (a b : ℝ) {w : ℝ} (hw : 0 ≤ w) (h : b - a ≤ w^2) :
    volume (squareBand a b) ≤ ENNReal.ofReal (2*w) := by
  refine (squareBand_vol _ _).trans (ENNReal.ofReal_le_ofReal ?_)
  have ha := (Real.sqrt_le_iff.mp (le_refl (Real.sqrt a))).2
  have hl : Real.sqrt b ≤ Real.sqrt a + w := Real.sqrt_le_iff.mpr
    ⟨by positivity, by nlinarith [Real.sqrt_nonneg a]⟩
  linarith

theorem squareBand_off (a b : ℝ) {δ : ℝ} (hd : 0 < δ) (ht : 0 < t)
    (hw : b-a ≤ 13*t) :
    volume (squareBand (max a (δ^2)) b) ≤ ENNReal.ofReal (26*t/δ) := by
  refine (squareBand_vol _ _).trans (ENNReal.ofReal_le_ofReal ?_)
  let c := max a (δ^2)
  change 2 * (Real.sqrt b - Real.sqrt c) ≤ _
  have hc : δ^2 ≤ c := le_max_right _ _
  have h' : δ ≤ Real.sqrt c := Real.le_sqrt_of_sq_le hc
  rcases le_or_gt b c with he|he
  · exact (mul_nonpos_of_nonneg_of_nonpos two_pos.le (sub_nonpos.mpr
      (Real.sqrt_le_sqrt he))).trans (by positivity)
  have hc0 : 0 ≤ c := (sq_nonneg _).trans hc
  have hb0 := hc0.trans he.le
  have h0 := Real.sqrt_le_sqrt he.le
  rw [le_div_iff₀ hd]
  have hd' : δ ≤ Real.sqrt b + Real.sqrt c := by linarith [Real.sqrt_nonneg b]
  nlinarith [Real.sq_sqrt hc0, Real.sq_sqrt hb0,
    mul_le_mul_of_nonneg_left hd' (sub_nonneg.mpr h0), (show a ≤ c from le_max_left _ _)]


def planarSet (t a c z : ℝ) :=
  {q : ℝ × ℝ | |q.1-c| ≤ 5*z ∧
    1-5*t ≤ q.1^2 + q.2^2 + a ∧ q.1^2 + q.2^2 + a ≤ 1+8*t}

theorem planarSet_meas (t a c z : ℝ) : MeasurableSet (planarSet t a c z) := by
  change MeasurableSet (((fun q : ℝ × ℝ => |q.1-c|) ⁻¹' Iic (5*z)) ∩
    ((fun q : ℝ × ℝ => q.1^2 + q.2^2 + a) ⁻¹' Icc (1-5*t) (1+8*t)))
  exact (measurableSet_Iic.preimage (by fun_prop)).inter
    (measurableSet_Icc.preimage (by fun_prop))

theorem plane_convert (t a c z : ℝ) :
    volume (slab 2 t a c z) = volume (planarSet t a c z) := by
  have h := (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp _)
  refine Eq.trans (congrArg volume ?_) (h.measure_preimage (planarSet_meas t a c z).nullMeasurableSet)
  ext p
  simp [slab, shellSet, planarSet, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
    sq_abs, and_comm]

theorem plane_y {δ : ℝ} (c : ℝ) (hd : 0 < δ) (ht : 0 < t) :
    volume {q ∈ planarSet t a c z | δ^2 ≤ q.2^2} ≤ ENNReal.ofReal (26*t/δ * (10*z)) := by
  refine slice_measure ((planarSet_meas t a c z).inter
    (measurableSet_le measurable_const (by fun_prop : Measurable fun q : ℝ × ℝ => q.2^2)))
    (I := Icc (c-5*z) (c+5*z)) measurableSet_Icc
    (fun x y h => ?_) (by positivity) ?_ (fun x => ?_)
  · have hh : |x-c| ≤ 5*z := h.1.1
    exact ⟨by linarith [(abs_le.mp hh).1], by linarith [(abs_le.mp hh).2]⟩
  · rw [Real.volume_Icc]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  · refine le_trans (measure_mono ?_) (squareBand_off (1-5*t-a-x^2) (1+8*t-a-x^2)
      hd ht (by linarith))
    intro y h
    have h' : 1-5*t ≤ x^2+y^2+a ∧ x^2+y^2+a ≤ 1+8*t := h.1.2
    exact ⟨max_le (by linarith) h.2, by linarith⟩

theorem plane_x {δ : ℝ} (c : ℝ) (hd : 0 < δ) (ht : 0 < t) (ht' : t < 1/32)
    (ha : 0 ≤ a) (hz : 0 < z) (hz' : z ≤ 1) (hzt : t ≤ 4*z) :
    volume {q ∈ planarSet t a c z | δ^2 ≤ q.1^2} ≤
      ENNReal.ofReal (26*t/δ * (26 * Real.sqrt z)) := by
  let S := {q ∈ planarSet t a c z | δ^2 ≤ q.1^2}
  have hm : MeasurableSet S := (planarSet_meas t a c z).inter
    (measurableSet_le measurable_const (by fun_prop : Measurable fun q : ℝ × ℝ => q.1^2))
  change (volume.prod volume) S ≤ _
  rw [← Measure.measurePreserving_swap.measure_preimage hm.nullMeasurableSet]
  refine slice_measure (hm.preimage measurable_swap)
    (I := squareBand (1-a-c^2-80*z) (1-a-c^2+80*z)) (squareBand_meas _ _)
    (fun y x h => ?_) (by positivity) ?_ (fun y => ?_)
  · have h' : |x-c| ≤ 5*z := h.1.1
    have h'' : 1-5*t ≤ x^2+y^2+a ∧ x^2+y^2+a ≤ 1+8*t := h.1.2
    have hx : |x| ≤ 2 := abs_le.mpr
      ⟨by nlinarith [sq_nonneg y], by nlinarith [sq_nonneg y]⟩
    have hc : |x+c| ≤ 9 := by
      rw [abs_le] at hx h' ⊢
      constructor <;> linarith
    have hw : |x^2-c^2| ≤ 45*z := by
      rw [sq_sub_sq, abs_mul]
      linarith only [mul_le_mul hc h' (abs_nonneg _) (by norm_num)]
    rw [abs_le] at hw
    exact ⟨by linarith, by linarith⟩
  · rw [show 26 * Real.sqrt z = 2 * (13 * Real.sqrt z) by ring]
    exact squareBand_short _ _ (by positivity) (by nlinarith [Real.sq_sqrt hz.le])
  · refine le_trans (measure_mono ?_) (squareBand_off (1-5*t-a-y^2) (1+8*t-a-y^2)
      hd ht (by linarith))
    intro x h
    have h' : 1-5*t ≤ x^2+y^2+a ∧ x^2+y^2+a ≤ 1+8*t := h.1.2
    exact ⟨max_le (by linarith) h.2, by linarith⟩


theorem plane_short (c : ℝ) (ht : admissible e t) (he : 0 < e) (ha : 0 ≤ a)
    (hok : a < 1-e) (hz : 0 < z) (hz' : z ≤ 1) (hzt : t ≤ 4*z) :
    volume (slab 2 t a c z) ≤
      ENNReal.ofReal (1000 / Real.sqrt (e/4) * t * Real.sqrt z) := by
  let δ := Real.sqrt (e/4)
  have hd : 0 < δ := by unfold δ; positivity
  have h1 := ht.1
  have hin : planarSet t a c z ⊆
      {q ∈ planarSet t a c z | δ^2 ≤ q.1^2} ∪ {q ∈ planarSet t a c z | δ^2 ≤ q.2^2} := by
    intro p hp
    have hd2 : δ^2 = e/4 := Real.sq_sqrt (by positivity)
    rcases le_or_gt (δ^2) (p.1^2) with h|h
    · exact Or.inl ⟨hp,h⟩
    · exact Or.inr ⟨hp, by linarith [ht.2.2,hp.2.1]⟩
  rw [plane_convert]
  refine (measure_mono hin).trans ((measure_union_le _ _).trans
    ((add_le_add (plane_x c hd h1 ht.2.1 ha hz hz' hzt) (plane_y c hd h1)).trans ?_))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  change _ ≤ 1000 / δ * t * Real.sqrt z
  have hz2 : z ≤ Real.sqrt z := by nlinarith [Real.sq_sqrt hz.le, Real.sqrt_nonneg z]
  field_simp
  linarith

def slabConstant (r : ℕ) (e : ℝ) :=
  shellConstant r + 10 * shellConstant (r-1) + 1000 / Real.sqrt (e/4)

theorem slabConstant_ge (r : ℕ) (e : ℝ) : shellConstant r ≤ slabConstant r e := by
  have hL : 0 < L (r-1) := weyl_pos _ le_rfl
  have h : 0 ≤ shellConstant (r-1) := by unfold shellConstant; positivity
  unfold slabConstant
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)

theorem slab_all [NeZero r] (hr : 2 ≤ r) (he : 0 < e) (ht : admissible e t)
    (ha : 0 ≤ a) (hok : radiusOK r e a) (c : ℝ) (hz : 0 < z) (hzt : t ≤ 4*z) :
    volume (slab r t a c z) ≤ ENNReal.ofReal (slabConstant r e * t * levelFactor r z) := by
  have h1 := ht.1
  have hK := shellConstant_pos r hr
  rcases le_or_gt z 1 with hz'|hz'
  · by_cases h : r = 2
    · subst r
      have ha' : a < 1 - e := hok.resolve_left (not_not.mpr rfl)
      refine (plane_short c ht he ha ha' hz hz' hzt).trans (ENNReal.ofReal_le_ofReal ?_)
      have h1' := shellConstant_pos 2 le_rfl
      have hL : 0 < L (2-1) := weyl_pos _ le_rfl
      have hK' : 0 ≤ shellConstant (2-1) := by unfold shellConstant; positivity
      simp only [levelFactor, ↓reduceIte]
      gcongr
      exact le_add_of_nonneg_left (by positivity)
    · cases r with
      | zero => omega
      | succ m =>
        have hm : 2 ≤ m := by omega
        refine (slab_high hm h1 ht.2.1 ha c hz).trans (ENNReal.ofReal_le_ofReal ?_)
        rw [levelFactor, ite_eq_right h]
        gcongr
        unfold slabConstant
        simp only [Nat.add_sub_cancel]
        exact le_add_of_le_of_nonneg (le_add_of_nonneg_left hK.le) (by positivity)
  · have hk : 1 ≤ levelFactor r z := by
      unfold levelFactor
      split
      · exact Real.one_le_sqrt.mpr hz'.le
      · exact hz'.le
    refine (measure_mono (show slab r t a c z ⊆ shellSet t a r from fun _ h => h.1)).trans ?_
    rw [← ENNReal.ofReal_toReal (shell_bounded r t a).measure_lt_top.ne]
    apply ENNReal.ofReal_le_ofReal
    exact (shell_upper hr h1 ht.2.1 ha).trans
      ((le_mul_of_one_le_right (mul_pos hK h1).le hk).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (slabConstant_ge _ _) h1.le) (zero_le_one.trans hk)))


theorem slab_level (hr : 2 ≤ r) (he : 0 < e) : Slabs r e (slabConstant r e) := by
  intro t ht a b ha hb hok l hl hl' u hu
  have : NeZero r := ⟨by omega⟩
  have ht0 := ht.1
  have hu0 := hu.1
  let z := t / (u * ‖l‖)
  let c := (‖l‖^2 + b - a) / (2*‖l‖)
  let v : X r := EuclideanSpace.single 0 ‖l‖
  have hv : ‖l‖ = ‖v‖ := by simp [v]
  let R := Submodule.reflection (Submodule.span ℝ {l-v})ᗮ
  have hR : R l = v := Submodule.reflection_sub hv
  have hz : 0 < z := div_pos ht0 (mul_pos hu0 hl)
  have hz' : t ≤ 4*z := by
    unfold z
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left
      (mul_le_mul hu.2 hl' hl.le zero_le_one) ht0.le]
  have hsub : {p | u ≤ shifted t a b l p} ⊆ R ⁻¹' slab r t a c z := by
    intro p hp
    have h := level_shell hu0 hp
    have hp' : u ≤ shifted t a b l p := hp
    rw [shifted, indicator_of_mem h, ← one_div, le_div_iff₀ (weight_pos ht0 _), weight] at hp'
    have hx : |‖p-l‖^2 + b - 1| ≤ t/u := by
      rw [le_div_iff₀ hu0]
      field_simp at hp'
      linarith [mul_pos hu0 ht0]
    have hdot : inner ℝ p l = ‖l‖ * R p 0 := by
      rw [← R.inner_map_map p l, hR]
      simp [v, EuclideanSpace.inner_single_right]
    rw [norm_sub_sq_real, hdot, abs_le] at hx
    have hu' : t ≤ t/u := (le_div_iff₀ hu0).mpr (mul_le_of_le_one_right ht0.le hu.2)
    have hz'' : z * ‖l‖ = t/u := by unfold z; field_simp
    have hc : c * (2*‖l‖) = ‖l‖^2+b-a := div_mul_cancel₀ _ (by positivity)
    refine ⟨?_, abs_le.mpr ⟨?_,?_⟩⟩
    · simpa only [shellSet, mem_ofPred_eq, R.norm_map] using h
    · apply le_of_mul_le_mul_right _ hl
      linarith only [hx.2,h.1,hz'',hc,hu',ht0]
    · apply le_of_mul_le_mul_right _ hl
      linarith only [hx.1,h.2,hz'',hc,hu',ht0]
  have hvol := measure_mono (μ := volume) hsub
  rw [R.measurePreserving.measure_preimage (slab_meas _ _ _ _ _).nullMeasurableSet] at hvol
  have hK := (shellConstant_pos r hr).trans_le (slabConstant_ge r e)
  have hpos : 0 ≤ levelFactor r z := by unfold levelFactor; split <;> positivity
  exact (ENNReal.toReal_le_of_le_ofReal (by positivity)
    (hvol.trans (slab_all hr he ht ha hok c hz hz')))

theorem angular_estimate (hr : 2 ≤ r) (he : 0 < e) :
    Angular r e (200 * slabConstant r e / (2*Real.pi)^r) :=
  angular_from_slabs hr (slabConstant_ge r e) (slab_level hr he)

theorem angular_mono {C D : ℝ} (hc : C ≤ D) (h : Angular r e C) : Angular r e D := by
  intro t ht a b ha hb hu hok l hl
  have h1 := ht.1
  have h2 := psi_pos r h1 (by linarith [ht.2.1])
  have h3 := profile_nonneg r h1 hl.le
  exact (h t ht a b ha hb hu hok l hl).trans (by gcongr)

end Packing.Product
