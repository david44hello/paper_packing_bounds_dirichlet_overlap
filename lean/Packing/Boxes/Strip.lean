-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - The localization geometry of the empty list, including very thin convex sections.
module
public import Packing.Core
public import Packing.Boxes.Plane

@[expose] public noncomputable section
open MeasureTheory Set Bornology Filter
open scoped Pointwise ENNReal Topology
namespace Packing.Boxes
variable {m : ℕ} {U : Set (X (m+1))} {v b k : ℝ}

open Metric
open scoped RealInnerProductSpace
variable {S : Set (X m)} {x n u : X m} {R ρ η : ℝ}

/-- The local strip condition in the proof of A10.2. Finite endpoints suffice on
each ball. The lower interior may be empty for thin sections. -/
def StripAt (S : Set (X m)) (R ρ : ℝ) (x : X m) : Prop :=
  ∃ (n : X m) (a b : ℝ), ‖n‖ = 1 ∧ a ≤ b ∧ ∀ z ∈ ball x (2*R),
    (a+ρ/2 < ⟪z,n⟫ → ⟪z,n⟫ < b-ρ/2 → z ∈ S) ∧
    (⟪z,n⟫ < a-ρ/2 ∨ b+ρ/2 < ⟪z,n⟫ → z ∉ closure S)

/-- Scalar localization input from the last two paragraphs of the proof of
the high-frequency paper, version 2, A10.2. For s > 0 the strip condition
outside Y bounds the scalar index T.T S s by C times the volume of Y.
There is no enclosing set or projection estimate among the hypotheses. -/
def StripLocalization (T : Hemisphere m) : Prop :=
  ∀ s : ℝ, 0 < s → ∃ R ρ C : ℝ, 10 < R ∧ 0 < ρ ∧ ρ < 1 ∧ 0 < C ∧
    ∀ S, Usable S → ∀ Y : Set (X m), MeasurableSet Y → IsBounded Y →
      (∀ x ∈ tube S R, x ∉ Y → StripAt S R ρ x) → T.T S s ≤ C * vol Y

lemma half_strip {y : X m} (hu : Supports S y u) (hy : y ∈ ball x (2*R))
    (hn : ‖n-u‖ ≤ ρ/(8*R)) (hR : 0 < R) (hρ : 0 < ρ) :
    ∀ z ∈ closure S ∩ ball x (2*R), ⟪z,n⟫ ≤ ⟪y,n⟫ + ρ/2 := by
  intro z hz
  have hdist : ‖z-y‖ ≤ 4*R := by
    rw [← dist_eq_norm]
    linarith [dist_triangle z x y,mem_ball.mp hy,mem_ball.mp hz.2,dist_comm y x]
  have hb := (real_inner_le_norm (z-y) (n-u)).trans
    (mul_le_mul hdist hn (norm_nonneg _) (by positivity))
  have he : 4*R*(ρ/(8*R)) = ρ/2 := by field_simp; norm_num
  rw [he,inner_sub_left,inner_sub_right,inner_sub_right] at hb
  linarith [hu.2 z hz.1]

lemma strip_of_near (hs : Usable S) (hx : x ∈ tube S R) (hR : 0 < R) (hρ : 0 < ρ)
    (hn : ‖n‖ = 1)
    (hnear : ∀ y ∈ ball x (2*R), ∀ u, Supports S y u →
      ‖n-u‖ ≤ ρ/(8*R) ∨ ‖-n-u‖ ≤ ρ/(8*R)) : StripAt S R ρ x := by
  let Z := closure S ∩ ball x (2*R)
  let E := (fun z => ⟪z,n⟫) '' Z
  have hZ : Z.Nonempty := by
    obtain ⟨y,hy,hd⟩ := hx
    exact ⟨y,hy.1,mem_ball.mpr (by rw [dist_comm]; linarith)⟩
  have hE : E.Nonempty := hZ.image _
  have hb : IsBounded E := ((isCompact_closedBall x (2*R)).image
    (show Continuous (fun z => ⟪z,n⟫) by fun_prop)).isBounded.subset
      (image_mono (inter_subset_right.trans ball_subset_closedBall))
  refine ⟨n,sInf E,sSup E,hn,csInf_le_csSup hE hb.bddBelow hb.bddAbove,?_⟩
  intro z hz
  constructor
  · intro ha hb'
    by_contra hzs
    obtain ⟨u,hu⟩ := supporting hs (ne_empty_iff_nonempty.mp
      (fun he => by simp [tube,he] at hx)) hzs
    rcases hnear z hz u hu with h|h
    · have hi : sSup E ≤ ⟪z,n⟫ + ρ/2 := csSup_le hE (by
        rintro _ ⟨p,hp,rfl⟩
        exact half_strip hu hz h hR hρ _ hp)
      linarith
    · have hi : ⟪z,n⟫ - ρ/2 ≤ sInf E := le_csInf hE (by
        rintro _ ⟨p,hp,rfl⟩
        have hh := half_strip hu hz h hR hρ _ hp
        rw [inner_neg_right,inner_neg_right] at hh
        linarith)
      linarith
  · intro h hz'
    have hm : ⟪z,n⟫ ∈ E := ⟨z,⟨hz',hz⟩,rfl⟩
    rcases h with h|h
    · linarith [csInf_le hb.bddBelow hm]
    · linarith [le_csSup hb.bddAbove hm]

/-- A direction q detects the first normal and has little response to the second.
Two such directions distinguish every pair of translates of the exceptional set. -/
def Detects (q r n : X m) := 3 ≤ ⟪q,n⟫ ∧ |⟪r,n⟫| ≤ 1

def sidePatch (S : Set (X m)) (R : ℝ) (q r : X m) :=
  {x | ∃ y n, Supports S y n ∧ Detects q r n ∧ dist x y < 3*R}

def patch (S : Set (X m)) (R : ℝ) (q r : X m) :=
  thickening (2*R) S ∩ sidePatch S R q r ∩ sidePatch S R r q

lemma patch_open (S : Set (X m)) (R : ℝ) (q r : X m) : IsOpen (patch S R q r) := by
  have ho (q r : X m) : IsOpen (sidePatch S R q r) := by
    apply isOpen_iff_forall_mem_open.mpr
    rintro x ⟨y,n,h1,h2,h3⟩
    exact ⟨ball y (3*R),fun _ h => ⟨y,n,h1,h2,h⟩,isOpen_ball,h3⟩
  exact (isOpen_thickening.inter (ho q r)).inter (ho r q)

lemma detector (hn : ‖n‖ = 1) (hu : ‖u‖ = 1) (he : 0 < η)
    (hd : η ≤ 1-⟪n,u⟫^2) :
    ∃ q, ‖q‖ ≤ 8/η ∧ ⟪q,n⟫ = 4 ∧ ⟪q,u⟫ = 0 := by
  let c := ⟪n,u⟫
  have h : 0 < 1-c^2 := he.trans_le hd
  have hc : |c| ≤ 1 := by simpa [hn,hu] using abs_real_inner_le_norm n u
  refine ⟨(4/(1-c^2)) • (n - c • u), ?_, ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have h₀ : ‖n-c • u‖ ≤ 2 := by
      apply (norm_sub_le ..).trans
      rw [norm_smul,hn,hu,Real.norm_eq_abs]; linarith
    apply (mul_le_mul_of_nonneg_left h₀ (by positivity : 0 ≤ 4/(1-c^2))).trans
    rw [div_mul_eq_mul_div,show (4:ℝ)*2 = 8 by norm_num]
    exact div_le_div_of_nonneg_left (by norm_num) he hd
  · rw [real_inner_smul_left,inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,
      hn,real_inner_comm n u]
    change 4/(1-c^2)*(1^2-c*c) = 4
    field_simp
  · rw [real_inner_smul_left,inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,hu]
    simp [c]

lemma detects_near {q r q' r' : X m} (hn : ‖n‖ = 1) (hq : ⟪q,n⟫ = 4)
    (hr : ⟪r,n⟫ = 0) (hq' : dist q q' < 1) (hr' : dist r r' < 1) :
    Detects q' r' n := by
  have h₁ := inner_dist hn q q'
  have h₂ := inner_dist hn r r'
  have h₃ := inner_dist hn r' r
  rw [dist_comm] at h₃
  exact ⟨by linarith,abs_le.mpr ⟨by linarith,by linarith⟩⟩

lemma bad_patch (hs : Usable S) (hR : 0 < R) (hρ : 0 < ρ)
    (hη : η = (ρ/(8*R))^2/2) {P : Finset (X m)}
    (hP : ∀ u : X m, ‖u‖ ≤ 8/η → ∃ z ∈ P, dist u z < 1)
    (hx : x ∈ tube S R) (hbad : ¬ StripAt S R ρ x) :
    ∃ q ∈ P, ∃ r ∈ P, x ∈ patch S R q r := by
  obtain ⟨y,hy,hxy⟩ := hx
  obtain ⟨n,hn⟩ := frontier_normal hs hy
  have hx' : x ∈ tube S R := ⟨y,hy,hxy⟩
  have h := mt (strip_of_near hs hx' hR hρ hn.1) hbad
  push Not at h
  obtain ⟨z,hz,u,hu,h₁,h₂⟩ := h
  have he : 0 < η := by rw [hη]; positivity
  have hd : η ≤ 1-⟪n,u⟫^2 := by
    have h₃ := pow_le_pow_left₀ (by positivity) h₁.le 2
    have h₄ := pow_le_pow_left₀ (by positivity) h₂.le 2
    rw [norm_sub_sq_real,hn.1,hu.1] at h₃
    rw [norm_sub_sq_real,norm_neg,hn.1,hu.1,inner_neg_left] at h₄
    rcases le_total 0 ⟪n,u⟫ with hp|hp
    · have ha : ⟪n,u⟫ ≤ 1 := by simpa [hn.1,hu.1] using real_inner_le_norm n u
      nlinarith
    · have ha : -1 ≤ ⟪n,u⟫ := by simpa [hn.1,hu.1] using (abs_le.mp
        (abs_real_inner_le_norm n u)).1
      nlinarith
  obtain ⟨q,hq,hq₁,hq₂⟩ := detector hn.1 hu.1 he hd
  obtain ⟨r,hr,hr₁,hr₂⟩ := detector hu.1 hn.1 he (by rw [real_inner_comm]; exact hd)
  obtain ⟨q',hq',hq''⟩ := hP q hq
  obtain ⟨r',hr',hr''⟩ := hP r hr
  refine ⟨q',hq',r',hr',⟨thickening_mono (by linarith) _ (tube_thick hx'),
    y,n,hn,detects_near hn.1 hq₁ hr₂ hq'' hr'',by linarith⟩,
    z,u,hu,detects_near hu.1 hr₁ hq₂ hr'' hq'',?_⟩
  rw [dist_comm]
  linarith [mem_ball.mp hz]

end Packing.Boxes
