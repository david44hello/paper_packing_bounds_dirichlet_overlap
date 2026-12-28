-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - The Fourier shell estimates for nested domains in Section 2.
module
public import Packing.Shell.Kernel

@[expose] public noncomputable section
open MeasureTheory Set Module
open scoped InnerProductSpace
namespace Packing.Shell
variable {d : ℕ} {t : ℝ}

open Metric
open scoped ENNReal

/-- Squared radii are Lipschitz coordinates for volumes from dimension two up.
Induction uses b^(k+1)-a^(k+1) = b(b^k-a^k) + a^k(b-a). -/
private theorem annular_power {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 2)
    (n : ℕ) (hn : 2 ≤ n) : b^n-a^n ≤ 4^n * (b^2-a^2) := by
  have h : 0 ≤ b^2 - a^2 := sub_nonneg.mpr (pow_le_pow_left₀ ha hab _)
  induction n, hn using Nat.le_induction with
  | base => linarith
  | succ n hn ih =>
    have hx : a^n ≤ (4:ℝ)^n * (b+a) := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
      rw [hk, pow_succ, pow_succ]
      have hb' := ha.trans hab
      exact mul_le_mul (pow_le_pow_left₀ ha (show a ≤ 4 by linarith) _)
        (show a ≤ 4 * (b+a) by linarith) ha (by positivity) |>.trans_eq (mul_assoc _ _ _).symm
    have h1 := mul_le_mul_of_nonneg_right hx (sub_nonneg.mpr hab)
    have h2 := mul_le_mul_of_nonneg_left ih (ha.trans hab)
    have h3 := mul_le_mul_of_nonneg_right hb (mul_nonneg (pow_nonneg (show (0:ℝ) ≤ 4 by norm_num) n) h)
    rw [pow_succ, pow_succ, pow_succ]
    linarith [mul_nonneg (pow_nonneg (show (0:ℝ) ≤ 4 by norm_num) n) h]

variable (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure E)] [Nontrivial E]

def annConst := (4:ℝ)^(finrank ℝ E) * 13 * volume.real (ball (0 : E) 1)

omit [FiniteDimensional ℝ E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
    [Nontrivial E] in
theorem annConst_nonneg : 0 ≤ annConst E := by
  unfold annConst
  positivity

variable {E}

/-- Annular slice. In dimension one keep the distance u from the origin. -/
theorem annular_volume (ht : 0 < t) (ht' : t < 1/32) {u r : ℝ}
    (hu : 0 < u) (hu' : u ≤ 1) (hr : r ≤ 1)
    (s : Set E) (hs : ∀ x ∈ s, r ≤ ‖x‖^2 ∧ ‖x‖^2 ≤ r + 13*t)
    (hs' : ∀ x ∈ s, finrank ℝ E = 1 → u ≤ ‖x‖) :
    volume.real s ≤ annConst E * t / u := by
  rcases s.eq_empty_or_nonempty with h|⟨x,hx⟩
  · simp only [h, measureReal_empty]
    exact div_nonneg (mul_nonneg (annConst_nonneg E) ht.le) hu.le
  let a := Real.sqrt r
  let b := Real.sqrt (r+13*t)
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have hab : a ≤ b := Real.sqrt_le_sqrt (by linarith)
  have hb2 : b^2 = r + 13*t := Real.sq_sqrt ((sq_nonneg _).trans (hs x hx).2)
  have hh : b ≤ 2 := by nlinarith
  have hl : r ≤ a^2 := by
    rcases le_total r 0 with h|h
    · exact h.trans (sq_nonneg _)
    exact (Real.sq_sqrt h).symm.le
  have hsub : s ⊆ closedBall 0 b \ ball 0 a := by
    intro y hy
    simp only [mem_sdiff, mem_closedBall, mem_ball, dist_zero_right, not_lt]
    exact ⟨by nlinarith [(hs y hy).2], Real.sqrt_le_iff.mpr ⟨norm_nonneg _, (hs y hy).1⟩⟩
  have h := measureReal_mono (μ := volume) hsub
    (measure_ne_top_of_subset sdiff_subset (measure_closedBall_lt_top ..).ne)
  rw [measureReal_sdiff (ball_subset_closedBall.trans (closedBall_subset_closedBall hab))
    measurableSet_ball (measure_closedBall_lt_top ..).ne, Measure.addHaar_real_closedBall _ _ hb,
    ← Measure.addHaar_real_closedBall_eq_addHaar_real_ball volume (0 : E) a, Measure.addHaar_real_closedBall _ _ ha,
    ← sub_mul] at h
  have hpow : (b^(finrank ℝ E) - a^(finrank ℝ E))*u ≤ 4^(finrank ℝ E) * 13 * t := by
    have hdim : 0 < finrank ℝ E := finrank_pos
    by_cases h1 : finrank ℝ E = 1
    · rw [h1, pow_one, pow_one, pow_one]
      have hub : u ≤ b := (hs' x hx h1).trans (by nlinarith [(hs x hx).2, norm_nonneg x])
      nlinarith [mul_le_mul_of_nonneg_left (show u ≤ b+a by linarith) (sub_nonneg.mpr hab)]
    have he := annular_power ha hab hh (finrank ℝ E) (by omega)
    have hnn : 0 ≤ (4:ℝ)^finrank ℝ E := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hu'
      (sub_nonneg.mpr (pow_le_pow_left₀ ha hab (finrank ℝ E))),
      mul_le_mul_of_nonneg_left (show b^2-a^2 ≤ 13*t by linarith) hnn]
  refine h.trans ((le_div_iff₀ hu).mpr ?_)
  unfold annConst
  linarith [mul_le_mul_of_nonneg_right hpow (measureReal_nonneg (μ := volume)
    (s := ball (0 : E) 1))]

theorem band_volume (hd : 2 ≤ d) (ht : 0 < t) (ht' : t < 1/32) :
    volume.real (band d t) ≤ annConst (X d) * t := by
  have : NeZero d := ⟨by omega⟩
  rw [← div_one (annConst (X d) * t)]
  apply annular_volume ht ht' zero_lt_one le_rfl (r := 1-5*t) (by linarith)
  · exact fun q hq => ⟨hq.1, by linarith [hq.2]⟩
  · intro q _ h
    simp [X, HeatDomain.Space] at h
    omega

/-- Orthogonal coordinates adapted to the shift. -/
theorem aligned {n : ℕ} (hd : 1 + n = d) (ξ : X d) :
    ∃ T : ℝ × X n → X d, MeasurePreserving T ∧
      ∀ x y, ‖T (x,y)‖^2 = x^2 + ‖y‖^2 ∧ ‖T (x,y) - ξ‖^2 = (x-‖ξ‖)^2 + ‖y‖^2 := by
  let A := WithLp 2 (ℝ × X n)
  have he : finrank ℝ A = finrank ℝ (X d) := by
    rw [(WithLp.linearEquiv 2 ℝ (ℝ × X n)).finrank_eq, Module.finrank_prod]
    simpa [X, HeatDomain.Space] using hd
  let L := (stdOrthonormalBasis ℝ A).equiv (stdOrthonormalBasis ℝ (X d)) (finCongr he)
  let u := WithLp.toLp 2 (‖ξ‖, (0 : X n))
  have hu : ‖L u‖ = ‖ξ‖ := by
    rw [L.norm_map, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
    exact (WithLp.prod_norm_sq_eq_of_L2 u).trans (by simp [u])
  let B := L.trans (Submodule.reflection (ℝ ∙ (L u - ξ))ᗮ)
  have hB : B u = ξ := Submodule.reflection_sub hu
  refine ⟨B ∘ WithLp.toLp 2, B.measurePreserving.comp (WithLp.volume_preserving_toLp ℝ (X n)),
    fun x y => ?_⟩
  simp only [Function.comp_apply]
  constructor
  · rw [B.norm_map]
    exact (WithLp.prod_norm_sq_eq_of_L2 _).trans (by simp [Real.norm_eq_abs])
  · conv_lhs => enter [1,1,2]; rw [← hB]
    rw [← map_sub, B.norm_map]
    exact (WithLp.prod_norm_sq_eq_of_L2 _).trans (by
      change ‖x-‖ξ‖‖^2 + ‖y-(0 : X n)‖^2 = _
      simp [Real.norm_eq_abs])

/-- A Fubini bound keeping the dependence on the outer set explicit. -/
theorem slice_bound {A B : Type} [MeasureSpace A] [MeasureSpace B]
    [SigmaFinite (volume : Measure B)] {s : Set (A × B)} {a : Set A}
    (hs : MeasurableSet s) (ha : MeasurableSet a) (hf : volume a ≠ ⊤)
    {C : ℝ} (hc : 0 ≤ C) (hmem : ∀ x y, (x,y) ∈ s → x ∈ a)
    (hvol : ∀ x, volume (Prod.mk x ⁻¹' s) ≠ ⊤)
    (hb : ∀ x, volume.real (Prod.mk x ⁻¹' s) ≤ C) :
    volume.real s ≤ volume.real a * C := by
  have h : volume s ≤ volume a * ENNReal.ofReal C := by
    rw [Measure.volume_eq_prod, Measure.prod_apply hs]
    calc
      _ ≤ ∫⁻ x, a.indicator (fun _ => ENNReal.ofReal C) x := by
        refine lintegral_mono fun x => ?_
        by_cases hx : x ∈ a
        · rw [indicator_of_mem hx, ← ENNReal.ofReal_toReal (hvol x)]
          exact ENNReal.ofReal_le_ofReal (hb x)
        rw [indicator_of_notMem hx]
        have he : Prod.mk x ⁻¹' s = ∅ := eq_empty_of_forall_notMem fun y hy => hx (hmem x y hy)
        simp [he]
      _ = _ := by rw [lintegral_indicator ha, setLIntegral_const, mul_comm]
  simpa [measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc] using
    ENNReal.toReal_mono (ENNReal.mul_ne_top hf ENNReal.ofReal_ne_top) h


def sectionFactor (d : ℕ) (w : ℝ) := if d = 2 then Real.sqrt w else w

def overlapConst (d : ℕ) := 1 + 2*annConst (X d) + 10 * annConst (X (d-1)) +
  2 * volume.real (closedBall (0 : X (d-1)) 1) * annConst ℝ

theorem overlapConst_ge (d : ℕ) : 2*annConst (X d) ≤ overlapConst d := by
  unfold overlapConst
  have h := annConst_nonneg (X (d-1))
  have := annConst_nonneg ℝ
  have hm : 0 ≤ volume.real (closedBall (0 : X (d-1)) 1) := measureReal_nonneg
  nlinarith

theorem overlapConst_pos (d : ℕ) : 0 < overlapConst d := by
  unfold overlapConst
  have h := annConst_nonneg (X (d-1))
  have := annConst_nonneg ℝ
  have := annConst_nonneg (X d)
  have hm : 0 ≤ volume.real (closedBall (0 : X (d-1)) 1) := measureReal_nonneg
  nlinarith

def tube (t : ℝ) (ξ : X d) (z : ℝ) :=
  band d t ∩ {p | |‖p-ξ‖^2 - 1| ≤ z}

theorem tube_measurable (ξ : X d) (z : ℝ) : MeasurableSet (tube t ξ z) :=
  band_measurable.inter (isClosed_le (by fun_prop) continuous_const).measurableSet

theorem tube_volume (hd : 2 ≤ d) (ht : 0 < t) (ht' : t < 1/32)
    {ξ : X d} (hx : 0 < ‖ξ‖) {z : ℝ} (hz : t ≤ z) :
    volume.real (tube t ξ z) ≤ overlapConst d * t * sectionFactor d (z/‖ξ‖) := by
  classical
  let n := d-1
  have hn : 1+n=d := by unfold n; omega
  have : NeZero n := ⟨by omega⟩
  obtain ⟨T,hT,hxy⟩ := aligned hn ξ
  let s := T ⁻¹' tube t ξ z
  have hs : MeasurableSet s := hT.measurable (tube_measurable _ _)
  let w := z/‖ξ‖
  have hw : 0 < w := div_pos (ht.trans_le hz) hx
  let u := if d = 2 then Real.sqrt w else 1
  have hu : 0 < u := by unfold u; split <;> positivity
  by_cases hlarge : 1/2 ≤ sectionFactor d w
  · have h := measureReal_mono (μ := volume) (show tube t ξ z ⊆ band d t from inter_subset_left)
      (band_compact ht').measure_lt_top.ne
    have hA := mul_le_mul_of_nonneg_right (overlapConst_ge d) ht.le
    exact h.trans ((band_volume hd ht ht').trans (by
      nlinarith [mul_le_mul_of_nonneg_left hlarge (mul_pos (overlapConst_pos d) ht).le]))
  have hu' : u ≤ 1 := by
    unfold u
    unfold sectionFactor at hlarge
    split_ifs at * <;> linarith
  have hball (x : ℝ) (y : X n) (h : (x,y) ∈ s) :
      1-5*t ≤ x^2+‖y‖^2 ∧ x^2+‖y‖^2 ≤ 1+8*t := by
    change T (x,y) ∈ tube t ξ z at h
    rw [← (hxy x y).1]
    exact h.1
  let a := closedBall (‖ξ‖/2) (5*w)
  have hstrip (x : ℝ) (y : X n) (h : (x,y) ∈ s) : x ∈ a := by
    have h1 := hball x y h
    change T (x,y) ∈ tube t ξ z at h
    have h2 : |‖T (x,y)-ξ‖^2 - 1| ≤ z := h.2
    rw [(hxy x y).2, abs_le] at h2
    unfold a
    rw [mem_closedBall, Real.dist_eq, abs_le]
    dsimp [w]
    rw [← mul_div_assoc, neg_div', div_le_iff₀ hx, le_div_iff₀ hx]
    constructor <;> linarith
  let outer := {p ∈ s | d ≠ 2 ∨ u ≤ ‖p.2‖}
  have hmo : MeasurableSet outer := by
    by_cases he : d = 2
    · simp only [outer, he, ne_eq, not_true_eq_false, false_or]
      exact hs.inter (measurableSet_le (measurable_const (a := u))
        (show Measurable (fun z : ℝ × X n => ‖z.2‖) by fun_prop))
    simpa [outer, he] using hs
  have hout : volume.real outer ≤ volume.real a * (annConst (X n) * t / u) := by
    refine slice_bound (s := outer) (a := a) hmo measurableSet_closedBall
      (measure_closedBall_lt_top ..).ne (div_nonneg
        (mul_nonneg (annConst_nonneg _) ht.le) hu.le) (fun x y h => hstrip x y h.1) ?_ ?_
    · intro x
      refine measure_ne_top_of_subset ?_ (show volume (closedBall (0 : X n) 2) ≠ ⊤ from
          measure_closedBall_lt_top.ne)
      intro y hy
      simp only [mem_closedBall,dist_zero_right]
      nlinarith [(hball x y hy.1).2, sq_nonneg x]
    · intro x
      apply annular_volume ht ht' hu hu' (r := 1-5*t-x^2) (by nlinarith)
      · intro y hy
        obtain ⟨h1,h2⟩ := hball x y hy.1
        constructor <;> linarith
      intro y hy hdim
      simp [X, HeatDomain.Space] at hdim
      exact hy.2.resolve_left (by omega)
  let innerPart := s \ outer
  have hin : volume.real innerPart ≤ 2 * volume.real (closedBall (0 : X n) 1) *
      annConst ℝ * t * sectionFactor d w := by
    by_cases he : d = 2
    · have hn1 : n = 1 := by omega
      have hu2 : u = sectionFactor d w := by simp [u, sectionFactor, he]
      have hsmall : u < 1/2 := by linarith
      let b := closedBall (0 : X n) u
      have hb : volume.real b = u * volume.real (closedBall (0 : X n) 1) := by
        rw [Measure.addHaar_real_closedBall' volume _ hu.le]
        simp [X, HeatDomain.Space, hn1]
      have hsmall' (x : ℝ) (y : X n) (h : (x,y) ∈ innerPart) : ‖y‖ < u :=
        lt_of_not_ge (fun hh => h.2 ⟨h.1, Or.inr hh⟩)
      have hmp : MeasurePreserving (@Prod.swap (X n) ℝ) :=
        Measure.measurePreserving_swap
      rw [measureReal_def, ← hmp.measure_preimage (hs.diff hmo).nullMeasurableSet,
        ← measureReal_def]
      refine le_trans (slice_bound (s := Prod.swap ⁻¹' innerPart) (a := b)
        (hmp.measurable (hs.diff hmo)) measurableSet_closedBall (measure_closedBall_lt_top ..).ne
        (div_nonneg (mul_nonneg (annConst_nonneg ℝ) ht.le) (by norm_num : (0:ℝ) ≤ 1/2))
        (fun y x h => by simpa [b, mem_closedBall] using (hsmall' x y h).le) ?_ ?_) ?_
      · intro y
        refine measure_ne_top_of_subset ?_ (show volume (closedBall (0 : ℝ) 2) ≠ ⊤ from
          measure_closedBall_lt_top.ne)
        intro x hx
        simp only [mem_closedBall, dist_zero_right, Real.norm_eq_abs]
        rw [abs_le]
        constructor <;> nlinarith [(hball x y hx.1).2, sq_nonneg ‖y‖]
      · intro y
        apply annular_volume ht ht' (by norm_num) (by norm_num)
          (r := 1-5*t-‖y‖^2) (by nlinarith)
        · intro x hx
          obtain ⟨h1,h2⟩ := hball x y hx.1
          rw [Real.norm_eq_abs, sq_abs]
          constructor <;> linarith
        intro x hx _
        have h₁ := (hball x y hx.1).1
        have h₂ := hsmall' x y hx
        nlinarith [sq_abs x, abs_nonneg x, Real.norm_eq_abs x, norm_nonneg y]
      rw [hb, hu2]
      exact le_of_eq (by ring)
    have h0 : innerPart = ∅ := eq_empty_of_forall_notMem fun p h => h.2 ⟨h.1, Or.inl he⟩
    rw [h0, measureReal_empty]
    simp only [sectionFactor, ite_eq_right he]
    have := annConst_nonneg ℝ
    positivity
  have htube : volume.real (tube t ξ z) = volume.real s := by
    rw [measureReal_def, measureReal_def, hT.measure_preimage (tube_measurable _ _).nullMeasurableSet]
  have hout' : volume.real outer ≤ 10 * annConst (X n) * t * sectionFactor d w := by
    rw [Real.volume_real_closedBall (by positivity : 0 ≤ 5*w)] at hout
    have hwu : w / u = sectionFactor d w := by
      unfold u sectionFactor
      split
      · exact (div_eq_iff (Real.sqrt_pos.mpr hw).ne').mpr (Real.mul_self_sqrt hw.le).symm
      simp
    rw [← hwu]
    exact hout.trans_eq (by ring)
  rw [htube, show s = outer ∪ innerPart from by
    ext p
    simp only [innerPart, outer, mem_union, mem_sdiff, mem_ofPred_eq]
    tauto]
  apply (measureReal_union_le _ _).trans
  have hh : 0 < sectionFactor d w := by unfold sectionFactor; split <;> positivity
  unfold overlapConst
  change _ ≤ (1 + 2 * annConst (X d) + 10 * annConst (X n) +
    2 * volume.real (closedBall (0 : X n) 1) * annConst ℝ) * t * sectionFactor d w
  linarith [mul_nonneg (mul_nonneg (show 0 ≤ 1+2*annConst (X d) by
    linarith [annConst_nonneg (X d)]) ht.le) hh.le]

end Packing.Shell
