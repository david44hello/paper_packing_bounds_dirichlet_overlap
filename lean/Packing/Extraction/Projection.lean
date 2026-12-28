-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Spectral projections and disjoint extraction in Section 7.
module
public import Packing.Core
public import Packing.Extraction.Phase

@[expose] public noncomputable section
open Bornology Filter MeasureTheory Set HeatDomain TauCeti TauCeti.Manifold
open PaperLib.RiemannianGeometry
open scoped InnerProductSpace RealInnerProductSpace Topology ENNReal Function
namespace Packing.Extraction
variable {d m : ℕ} {U V : Set (X d)} {s t k : ℝ}

open Metric

/-- The squared scale associated to volume v. -/
def scale (d : ℕ) (v : ℝ) := v ^ (2 / (d : ℝ))

theorem peak_pos (d : ℕ) (hs : 0 < s) : 0 < peak d s := by unfold peak; positivity

theorem peak_scale (hd : 2 ≤ d) {v : ℝ} (hv : 0 < v) (hs : 0 < s)
    (hvs : scale d v ≤ s) :
    peak d s * v ≤ peak d 1 * (scale d v / s) := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hav : 0 < scale d v := by unfold scale; positivity
  have ha : scale d v ^ ((d:ℝ)/2) = v := by
    rw [scale, ← Real.rpow_mul hv.le, div_mul_div_cancel₀ hd0.ne', div_self (by norm_num : (2:ℝ) ≠ 0),
      Real.rpow_one]
  have hh : (scale d v / s) ^ ((d:ℝ)/2) ≤ scale d v / s := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge (div_pos hav hs) ((div_le_one hs).mpr hvs)
        (show (1:ℝ) ≤ (d:ℝ)/2 by linarith)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hh (peak_pos _ one_pos).le)
  rw [peak, peak, mul_one, Real.mul_rpow (by positivity) hs.le,
    Real.div_rpow hav.le hs.le, ha, neg_div, Real.rpow_neg hs.le]
  ring

theorem pair_error (hd : 2 ≤ d) {r : ℝ} (hr : 0 < r) (p b : X d)
    (hV : IsOpen V) {v : ℝ} (hv : 0 < v)
    (he : Packing.vol ((U ∩ shift V b) ∩ ball p r) = v)
    (hs : 0 < s) (hvs : scale d v ≤ s) :
    gauss U p s + gauss V (p-b) s ≤ 1 +
        (peak d 1 + tailC d) * (scale d v / s + s/r^2) := by
  rw [gauss_shift hV]
  refine (gauss_pair (shift_open hV b) p hs).trans (add_le_add_right
    ((gauss_local (U ∩ shift V b) p hr hs).trans ?_) _)
  rw [he]
  have ht : 0 < tailC d := by unfold tailC; positivity
  have h0 : 0 < scale d v := by unfold scale; positivity
  linarith [peak_scale hd hv hs hvs, mul_nonneg ht.le (div_pos h0 hs).le,
    mul_nonneg (peak_pos d one_pos).le (div_pos hs (sq_pos_of_pos hr)).le]

theorem radius_upper {g : ℝ → ℝ} (hf : FaberKrahn d g)
    {h : RegularData U} (M : Modes h) (S : Finset ℕ)
    (p : X d) (hp : p ∈ U) (ht : 0 < t) (hS : ∀ i ∈ S, t * eigenvalue U i ≤ 1) :
    diagSq M S p ≤ peak d t * (Real.exp 1)^2 := by
  have hi := (phase_lower M S p hp ht hf).trans (phase_upper M S p ht hS)
  by_cases he : diagSq M S p = 0
  · rw [he]
    exact mul_nonneg (peak_pos _ ht).le (sq_nonneg _)
  rw [sq] at hi
  exact le_of_mul_le_mul_right hi ((diag_nonneg _ _ _).lt_of_ne (Ne.symm he))

def pairConst (d : ℕ) (C : ℝ) := C * (peak d 1 + tailC d)

theorem pairConst_pos {C : ℝ} (hC : 0 < C) : 0 < pairConst d C :=
  mul_pos hC (add_pos (peak_pos d one_pos) (by unfold tailC; positivity))

theorem phase_pair {g : ℝ → ℝ} (hf : FaberKrahn d g) {C : ℝ} (hC : 0 < C)
    (hg : ∀ m ∈ Ioo (0 : ℝ) 1, ∀ n ∈ Ioo (0 : ℝ) 1,
      ∀ e : ℝ, 0 ≤ e → m+n ≤ 1+e → 2 - C*e ≤ g m + g n)
    (hd : 2 ≤ d) {r : ℝ} (hr : 0 < r)
    {h : RegularData U} {j : RegularData V} (M : Modes h) (S : Finset ℕ)
    (B : Modes j) (R : Finset ℕ) (p b : X d) (hp : p ∈ U) (hq : p-b ∈ V)
    (hm : 0 < diagSq M S p) (hn : 0 < diagSq B R (p-b))
    {v : ℝ} (hv : 0 < v) (he : Packing.vol ((U ∩ shift V b) ∩ ball p r) = v)
    (hle : scale d v ≤ r^2) :
    phase M S p (scale d v) * phase B R (p-b) (scale d v) ≤
      Real.exp (2 * pairConst d C) * (scale d v / r^2)^2 *
        (phase M S p (r^2) * phase B R (p-b) (r^2)) := by
  have ha : 0 < scale d v := by unfold scale; positivity
  apply product_growth ha hle (pairConst_pos hC).le
  intro x hx
  have hx0 := ha.trans_le hx.1
  have h1 := (sq_pos_of_pos hm).trans_le (phase_lower M S p hp hx0 hf)
  have h2 := (sq_pos_of_pos hn).trans_le (phase_lower B R (p-b) hq hx0 hf)
  obtain ⟨u,du,_,hu⟩ := phase_deriv M S p hx0 hf
  obtain ⟨w,dw,_,hw⟩ := phase_deriv B R (p-b) hx0 hf
  refine ⟨h1,h2,u,w,du,dw,?_⟩
  have he' := pair_error hd hr p b j.isOpen hv he hx0 hx.1
  have hi := hg _ (gauss_bounds h p hx0) _ (gauss_bounds j (p-b) hx0) _
    (by have := peak_pos d one_pos; unfold tailC; positivity) he'
  rw [pairConst, mul_assoc C, mul_add x, ← mul_div_assoc, ← mul_div_assoc]
  exact hi.trans (add_le_add ((le_div_iff₀ h1).mpr hu) ((le_div_iff₀ h2).mpr hw))

theorem sqrt_product_bound {a b P z c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hp : 0 < P) (hz : 0 < z)
    (hi : a^2 * b^2 ≤ Real.exp (2*c) * z^2 * (P*a * (P*b))) :
    Real.sqrt a * Real.sqrt b ≤ Real.exp c * P * z := by
  have hh : a*b ≤ (Real.exp c * P * z)^2 := by
    apply le_of_mul_le_mul_right _ (mul_pos ha hb)
    rw [two_mul,Real.exp_add] at hi
    convert hi using 1 <;> ring
  rw [← Real.sqrt_mul ha.le]
  exact Real.sqrt_le_iff.mpr ⟨by positivity,hh⟩


/-- Uniform projection inequality at scale r, allowing a translated second drum. -/
def Projection (d : ℕ) (K : ℝ) : Prop :=
  ∀ {U V : Set (X d)} {h : RegularData U} {j : RegularData V} (M : Modes h) (B : Modes j)
    (r : ℝ), 0 < r → ∀ S R : Finset ℕ,
    (∀ i ∈ S, r^2 * eigenvalue U i ≤ 1) → (∀ i ∈ R, r^2 * eigenvalue V i ≤ 1) →
    ∀ p b : X d, p ∈ U → p-b ∈ V →
    radius M S p * radius B R (p-b) ≤ K * peak d (r^2) *
      (scale d (Packing.vol ((U ∩ shift V b) ∩ ball p r)) / r^2)

theorem projection (hd : 2 ≤ d) {g : ℝ → ℝ} (hf : FaberKrahn d g)
    (hprof : Profile g) (hcomp : Complementary g) :
    ∃ K : ℝ, 0 < K ∧ Projection d K := by
  obtain ⟨C,hC,hg⟩ := profile_pair hprof hcomp
  let c := pairConst d C
  refine ⟨Real.exp c * (Real.exp 1)^2,by positivity,?_⟩
  intro U V h j M B r hr S R hS hR p b hp hq
  let v := Packing.vol ((U ∩ shift V b) ∩ ball p r)
  have hv : 0 < v := ENNReal.toReal_pos
    (((h.isOpen.inter (shift_open j.isOpen b)).inter isOpen_ball).measure_pos volume
      ⟨p, ⟨hp,hq⟩, mem_ball_self hr⟩).ne'
    ((isBounded_ball.subset inter_subset_right).measure_lt_top.ne)
  have hr2 := sq_pos_of_pos hr
  let P := peak d (r^2) * (Real.exp 1)^2
  have hP : 0 < P := mul_pos (peak_pos _ hr2) (sq_pos_of_pos (Real.exp_pos _))
  have hz : 0 < scale d v / r^2 := by unfold scale; positivity
  suffices radius M S p * radius B R (p-b) ≤ Real.exp c * P * (scale d v / r^2) by
    convert this using 1
    dsimp [P,v]
    ring
  rcases (diag_nonneg M S p).eq_or_lt with hm|hm
  · rw [radius, ← hm,Real.sqrt_zero,zero_mul]; positivity
  rcases (diag_nonneg B R (p-b)).eq_or_lt with hn|hn
  · unfold radius; rw [← hn,Real.sqrt_zero,mul_zero]; positivity
  apply sqrt_product_bound hm hn hP hz
  rcases le_total (scale d v) (r^2) with hle|hle
  · have h0 : 0 < scale d v := by unfold scale; positivity
    refine (mul_le_mul (phase_lower M S p hp h0 hf) (phase_lower B R (p-b) hq h0 hf)
      (sq_nonneg _) ((sq_nonneg _).trans (phase_lower M S p hp h0 hf))).trans ?_
    refine (phase_pair hf hC hg hd hr M S B R p b hp hq hm hn hv rfl hle).trans ?_
    exact mul_le_mul_of_nonneg_left (mul_le_mul (phase_upper M S p hr2 hS)
      (phase_upper B R (p-b) hr2 hR)
      ((sq_nonneg _).trans (phase_lower B R (p-b) hq hr2 hf)) (mul_pos hP hm).le) (by positivity)
  · have hA := radius_upper hf M S p hp hr2 hS
    have hB := radius_upper hf B R (p-b) hq hr2 hR
    have hc : 0 < c := pairConst_pos hC
    have h1 : 1 ≤ Real.exp (2*c) := Real.one_le_exp_iff.mpr (by positivity)
    have h2 : 1 ≤ (scale d v / r^2)^2 := one_le_pow₀ ((one_le_div hr2).mpr hle)
    refine le_trans ?_ (le_mul_of_one_le_left
      (mul_pos (mul_pos hP hm) (mul_pos hP hn)).le (one_le_mul_of_one_le_of_one_le h1 h2))
    rw [sq,sq]
    exact mul_le_mul (mul_le_mul_of_nonneg_right hA hm.le)
      (mul_le_mul_of_nonneg_right hB hn.le) (by positivity) (by positivity)

open Classical in
def density {h : RegularData U} (M : Modes h) (x : X d) :=
  U.indicator (radius M (band h 1)) x

/-- Lemma 7.2 with the zero-extended norm of the full closed spectral band. -/
theorem lemma_7_2 (hd : 2 ≤ d) {g : ℝ → ℝ} (hf : FaberKrahn d g)
    (hprof : Profile g) (hcomp : Complementary g) :
    ∃ K : ℝ, 0 < K ∧ ∀ {U V : Set (X d)} {h : RegularData U} {j : RegularData V}
      (M : Modes h) (B : Modes j) (p : X d),
      density M p * density B p ≤ K * Packing.vol (U ∩ V ∩ ball p 1) ^ (2/(d:ℝ)) := by
  obtain ⟨K,hK,hh⟩ := projection hd hf hprof hcomp
  refine ⟨K * peak d 1, mul_pos hK (peak_pos _ one_pos), ?_⟩
  intro U V h j M B p
  have h0 : 0 ≤ Packing.vol (U ∩ V ∩ ball p 1) := ENNReal.toReal_nonneg
  have h1 := peak_pos d one_pos
  unfold density
  by_cases hu : p ∈ U
  · rw [indicator_of_mem hu]
    by_cases hv : p ∈ V
    · rw [indicator_of_mem hv]
      simpa only [shift,sub_zero,one_pow,div_one,scale, ofPred_mem_eq] using
        hh M B 1 one_pos (band h 1) (band j 1)
          (by simp) (by simp) p 0 hu (by simpa)
    · rw [indicator_of_notMem hv,mul_zero]; positivity
  · rw [indicator_of_notMem hu,zero_mul]; positivity

end Packing.Extraction
