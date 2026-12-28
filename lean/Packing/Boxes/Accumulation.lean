-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - From a single anchor list to a uniform positive high-frequency gain.
module
public import Packing.Core
public import Packing.Boxes.Cover
public import Packing.Boxes.Average

@[expose] public noncomputable section
open MeasureTheory Set Bornology Filter
open scoped Pointwise ENNReal Topology
namespace Packing.Boxes
variable {m : ℕ} {U : Set (X (m+1))} {v b k : ℝ}

open scoped symmDiff
variable {D : Sides m b} {A : Frame m} {T : Hemisphere m} {q : ℕ}
  {w l p τ η c B G u Q : ℝ}

/-- The two geometric estimates for an eligible anchor, with constants fixed before w.
The lower bound is written w / w^m instead of 1 / w^(m-1). -/
def Anchors (v : ℝ) (D : Sides m b) (w c B : ℝ) : Prop :=
  ∀ S₀, Usable S₀ → Fits D S₀ → v*D.size/2 ≤ vol S₀ →
    ∃ P : Finset (X m), Spaced w P ∧ c*w/w^m * D.H ≤ P.card ∧
      ∀ S, Usable S → Fits D S →
        ∃ J : Finset (X m), J ⊆ P ∧ Retained v D w S J ∧
          (P.card : ℝ) - J.card ≤ B/w^m * vol (S₀ ∆ S)

def score (A : Frame m) (U : Set (X (m+1))) (v : ℝ) (D : Sides m b)
    (l G u x : ℝ) :=
  G * D.H * weight A U v D x - u * window A U l x

lemma Layout.score_integral (h : Layout U v A D) (hG : 0 < G) (hu : 0 < u)
    {n : ℕ} (hn : 0 < (n:ℝ))
    (hQ : ∀ t : ℝ, |t| ≤ 1 → changeVol U (coord A (t,0)) ≤ Q*axial A U*D.H)
    (hw : u * (2*n*n*Q) ≤ G*v/8) :
    Integrable (score A U v D n G u) ∧
    3*(G*v/8)*axial A U*D.H ≤ ∫ x, score A U v D n G u x := by
  obtain ⟨hf,hf'⟩ := h.weight_integral
  obtain ⟨hi,hi'⟩ := window_bound h.op h.bd A hQ hn
  refine ⟨(hf.const_mul _).sub (hi.const_mul _), ?_⟩
  unfold score
  rw [integral_sub (hf.const_mul _) (hi.const_mul _), integral_const_mul, integral_const_mul]
  have ha : 0 ≤ axial A U := measureReal_nonneg
  have hH := D.H_pos
  linarith only [mul_le_mul_of_nonneg_left hf' (mul_pos hG hH).le,
    mul_le_mul_of_nonneg_left hi' hu.le, mul_le_mul_of_nonneg_right hw (mul_nonneg ha hH.le)]

lemma score_off (hu : 0 < u) (x : ℝ) (hx : x ∉ heights A U) :
    score A U v D l G u x ≤ 0 := by
  rw [score, weight_off hx, mul_zero, zero_sub]
  exact neg_nonpos.mpr (mul_nonneg hu.le (window_nonneg ..))

def ListEstimate (v η : ℝ) (D : Sides m b) (F : Packets T p w τ) : Prop :=
  ∀ S, Usable S → Fits D S → ∀ P, Spaced w P →
    ∀ J : Finset (X m), J ⊆ P → Retained v D w S J →
      F.speed S P ≤ base S (η*D.H) - F.ε*p*P.card/2 +
        37*F.ε*((P.card : ℝ)-J.card)

lemma empty_list {F : Packets T p w τ} (he : ListEstimate v η D F) (h : Layout U v A D) :
    ∀ᵐ x, F.speed (slice A U x) ∅ ≤ base (slice A U x) (η*D.H) := by
  filter_upwards [h.sections] with x hx
  simpa using he _ ⟨slice_open h.op A x, slice_bd h.bd A x, hx.1⟩ hx.2 ∅
    (by simp [Spaced]) ∅ (Finset.Subset.refl _) ⟨by simp, Or.inl rfl⟩

lemma anchor_cell {F : Packets T p w τ} (h : Layout U v A D)
    (hv : 0 < v) (hp : 0 < p) (hc : 0 < c) (hB : 0 < B) (hw : 0 < w)
    (hl : 1 ≤ l) (hlp : 8 ≤ l*p) (he : ListEstimate v η D F) (ha : Anchors v D w c B)
    (hG : G = F.ε*p/4 * (c*w/w^m)) (hu : u = 37*F.ε*(B/w^m))
    (a x : ℝ) (hx : x ∈ Ioc a (a+l)) (hc₀ : Convex ℝ (slice A U x)) (hf : Fits D (slice A U x)) :
    Cell A U F.speed w F.ε (fun y => base (slice A U y) (η*D.H))
      a (a+l) (l*score A U v D l G u x) := by
  have hε := F.eps.1
  have hG' : 0 < G := by rw [hG]; positivity
  have hu' : 0 < u := by rw [hu]; positivity
  have hl' : 0 < l := by linarith
  have hH := D.H_pos
  by_cases hx' : weight A U v D x ≤ 0
  · refine ⟨∅,fun _ => 0, by simp [Spaced], integrableOn_zero, ?_, ?_⟩
    · simpa using ae_restrict_of_ae (s := Ioc a (a+l)) (empty_list he h)
    · have hs : score A U v D l G u x ≤ 0 :=
        sub_nonpos.mpr ((mul_nonpos_of_nonneg_of_nonpos (mul_pos hG' hH).le hx').trans
          (mul_nonneg hu'.le (window_nonneg ..)))
      simpa using mul_nonpos_of_nonneg_of_nonpos hl'.le hs
  have hxH : x ∈ heights A U := by
    by_contra hn
    exact hx' (weight_off hn v D).le
  have hweight : weight A U v D x ≤ 1 := by
    rw [weight, indicator_of_mem hxH]
    linarith [(div_le_one D.size_pos).mpr hf.vol_le]
  have hbig : v*D.size/2 ≤ vol (slice A U x) := by
    rw [weight, indicator_of_mem hxH, not_le, sub_pos] at hx'
    linarith [(lt_div_iff₀ D.size_pos).mp hx']
  obtain ⟨P,hP,hN,hJ⟩ := ha _ ⟨slice_open h.op A x, slice_bd h.bd A x, hc₀⟩ hf hbig
  let I := Ioc a (a+l)
  have hd := delta_integrableOn h.op h.bd A x a (a+l)
  have hi : IntegrableOn (fun _ => -(F.ε*p*P.card/2)) I :=
    integrableOn_const measure_Ioc_lt_top.ne
  refine ⟨P,fun y => -(F.ε*p*P.card/2) + u * delta A U x y, hP,
    hi.add (hd.const_mul _), ?_, ?_⟩
  · filter_upwards [ae_restrict_of_ae h.sections] with y hy
    have hs : Usable (slice A U y) := ⟨slice_open h.op A y,slice_bd h.bd A y,hy.1⟩
    obtain ⟨J,hJ',hr,hbad⟩ := hJ _ hs hy.2
    have hi' := he _ hs hy.2 _ hP J hJ' hr
    rw [hu,delta]
    linarith only [hi', mul_le_mul_of_nonneg_left hbad (show 0 ≤ 37*F.ε by positivity)]
  · rw [integral_add hi (hd.const_mul _), integral_const_mul, setIntegral_const,
      smul_eq_mul, Real.volume_real_Ioc_of_le (by linarith), add_sub_cancel_left]
    have hmotion := (window_dominates h.op h.bd A hl' hx).trans
      (le_mul_of_one_le_left (window_nonneg ..) hl)
    have hsaving : G*D.H*weight A U v D x ≤ F.ε*p/4*P.card := by
      apply (mul_le_of_le_one_right (mul_pos hG' hH).le hweight).trans
      rw [hG,mul_assoc]
      exact mul_le_mul_of_nonneg_left hN (by positivity)
    unfold score
    linarith only [mul_le_mul_of_nonneg_left hsaving hl'.le,
      mul_le_mul_of_nonneg_left hmotion hu'.le,
      mul_le_mul_of_nonneg_right hlp (show 0 ≤ F.ε*P.card by positivity)]

/-- Choose the collar only after the axial constant, the cell length and the anchor
constants. The packet size can then be arbitrarily small. -/
lemma small_motion (hm : 2 ≤ m) (hv : 0 < v)
    (ha2 : A2 T) (ht : CoverEstimate T) (hz : UnitTube m) (hflat : PlaneExceptions m v)
    (hanchor : ∃ c B : ℝ, 0 < c ∧ 0 < B ∧ ∀ w : ℝ, 12 ≤ w →
      ∃ K : ℝ, ∀ {b : ℝ}, K ≤ b → ∀ D : Sides m b, Anchors v D w c B) :
    ∃ δ K : ℝ, 0 < δ ∧ ∀ {b : ℝ}, K ≤ b → ∀ (D : Sides m b) (U : Set (X (m+1)))
      (A : Frame m), Layout U v A D →
      (∀ t : ℝ, |t| ≤ 1 → changeVol U (coord A (t,0)) ≤ Q*axial A U*D.H) →
      ∀ q, Strict U q → δ*axial A U*D.H ≤ L (m+1)*vol U - q := by
  obtain ⟨p,hp,hp',hpack⟩ := ha2
  obtain ⟨c,B,hc,hB,ha⟩ := hanchor
  obtain ⟨n,hn⟩ := exists_nat_gt (max 1 (8/p))
  have hn' := (le_max_left _ _).trans hn.le
  have hnp := (div_le_iff₀ hp).mp ((le_max_right _ _).trans hn.le)
  let w := max 12 (32*37*B*(2*n*n*Q)/(p*c*v))
  have hw : 12 ≤ w := le_max_left _ _
  have hw' : 0 < w := by linarith
  obtain ⟨F⟩ := hpack w hw (p/72) (by positivity)
  let G := F.ε*p/4*(c*w/w^m)
  let u := 37*F.ε*(B/w^m)
  let η := G*v/8
  have hε := F.eps.1
  have hG : 0 < G := by unfold G; positivity
  have hu : 0 < u := by unfold u; positivity
  have he : 0 < η := by unfold η; positivity
  have hpay : u * (2*n*n*Q) ≤ G*v/8 := by
    have hh := (div_le_iff₀ (show 0 < p*c*v by positivity)).mp
      (show 32*37*B*(2*n*n*Q)/(p*c*v) ≤ w from le_max_right _ _)
    unfold G u
    field_simp
    linarith
  obtain ⟨K₁,h₁⟩ := uniform_cost hm ht hz (show 0 < η/9 by positivity)
  obtain ⟨K₂,h₂⟩ := hflat F.R F.ρ F.radius F.tolerance.1 F.tolerance.2 _
    (div_pos (show 0 < η/9 by positivity) F.pos)
  obtain ⟨K₃,h₃⟩ := ha w hw
  refine ⟨2*η/Real.pi, max K₁ (max K₂ K₃), by positivity, ?_⟩
  intro b hb D U A h hV q hq
  obtain ⟨hb₁,hb'⟩ := max_le_iff.mp hb
  obtain ⟨hb₂,hb₃⟩ := max_le_iff.mp hb'
  have hl : ListEstimate v η D F := fun _ hs hf _ hP _ hj hr =>
    F.list_bound (by positivity) hp' (by linarith) hv he (h₁ hb₁ D) (h₂ hb₂ D) hs hf hP hj hr
  obtain ⟨hg,hg'⟩ := h.base_integral (η*D.H)
  have hn0 : 0 < (n:ℝ) := zero_lt_one.trans_le hn'
  obtain ⟨hi,hi'⟩ := h.score_integral hG hu hn0 hV hpay
  have hoff : ∀ x, x ∉ heights A U → base (slice A U x) (η*D.H) = 0 := by
    intro x hx
    simp [base,not_nonempty_iff_eq_empty.mp hx,vol]
  have hh := F.phase.representatives.average h hq hn0 hg hi hoff (score_off hu)
    (anchor_cell h hv hp hc hB hw' hn' hnp hl (h₃ hb₃ D) rfl rfl)
  rw [hg'] at hh
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ Real.pi_pos]
  unfold η at *
  linarith only [hh,hi']

end Packing.Boxes
