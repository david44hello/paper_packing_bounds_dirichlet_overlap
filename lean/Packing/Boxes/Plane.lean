-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Quantitative failure of a supporting plane implies a short chord in a fixed finite net.
module
public import Packing.Core
public import Packing.Boxes.Thin
public import Packing.Boxes.Cover

@[expose] public noncomputable section
open MeasureTheory Set Bornology Filter
open scoped Pointwise ENNReal Topology
namespace Packing.Boxes
variable {m : ℕ} {U : Set (X (m+1))} {v b k : ℝ}

open Metric
open scoped RealInnerProductSpace
variable {S : Set (X m)} {D : Sides m b} {x y p n : X m} {R ρ : ℝ}

def Supports (S : Set (X m)) (y n : X m) :=
  ‖n‖ = 1 ∧ ∀ z ∈ closure S, ⟪z,n⟫ ≤ ⟪y,n⟫

lemma supporting (hs : Usable S) (hne : S.Nonempty) (hy : y ∉ S) :
    ∃ n, Supports S y n := by
  obtain ⟨f,hf⟩ := geometric_hahn_banach_open_point hs.2.2 hs.1 hy
  let u := (InnerProductSpace.toDual ℝ (X m)).symm f
  have hu (x) : ⟪x,u⟫ = f x :=
    (real_inner_comm ..).trans InnerProductSpace.toDual_symm_apply
  have hp : 0 < ‖u‖ := by
    obtain ⟨a,ha⟩ := hne
    apply norm_pos_iff.mpr
    intro hz
    have hh := hf a ha
    rw [← hu, ← hu y, hz] at hh
    simp at hh
  let n := ‖u‖⁻¹ • u
  refine ⟨n, norm_smul_inv_norm (norm_pos_iff.mp hp), ?_⟩
  have hsub : S ⊆ {x | ⟪x,n⟫ ≤ ⟪y,n⟫} := by
    intro z hz
    simp only [mem_ofPred_eq,n,real_inner_smul_right,hu]
    exact mul_le_mul_of_nonneg_left (hf z hz).le (by positivity)
  exact fun z hz => closure_minimal hsub (isClosed_le (by fun_prop) continuous_const) hz

lemma frontier_normal (hs : Usable S) (hy : y ∈ frontier S) : ∃ n, Supports S y n :=
  supporting hs (ne_empty_iff_nonempty.mp (fun he => by simp [he] at hy))
    (fun hh => hy.2 (hs.1.interior_eq.symm ▸ hh))

lemma inner_dist (hn : ‖n‖ = 1) (x y : X m) : ⟪x,n⟫ - ⟪y,n⟫ ≤ dist x y := by
  rw [← inner_sub_left, dist_eq_norm]
  simpa only [hn,mul_one] using real_inner_le_norm (x-y) n

lemma Supports.outside (hn : Supports S y n)
    (hx : ⟪y,n⟫ + R ≤ ⟪x,n⟫) : x ∉ thickening R S := by
  intro h
  obtain ⟨z,hz,hd⟩ := mem_thickening_iff.mp h
  linarith [hn.2 z (subset_closure hz),inner_dist hn.1 x z]

lemma finite_net (m : ℕ) (r : ℝ) :
    ∃ P : Finset (X m), (∀ z ∈ P, ‖z‖ ≤ r) ∧
      ∀ x : X m, ‖x‖ ≤ r → ∃ z ∈ P, dist x z < 1 := by
  obtain ⟨E,hE,hf,hc⟩ := (isCompact_closedBall (0 : X m) r).finite_cover_balls
    (show (0:ℝ) < 1 by norm_num)
  refine ⟨hf.toFinset, fun z hz => ?_, fun x hx => ?_⟩
  · simpa using hE (hf.mem_toFinset.mp hz)
  · obtain ⟨z,hz,hd⟩ := mem_iUnion₂.mp (hc (show x ∈ closedBall (0:X m) r by simpa))
    exact ⟨z,hf.mem_toFinset.mpr hz,hd⟩

lemma tube_thick (hx : x ∈ tube S R) : x ∈ thickening R S := by
  obtain ⟨y,hy,hxy⟩ := hx
  rw [← thickening_closure]
  exact mem_thickening_iff.mpr ⟨y,hy.1,hxy⟩

/-- No coarea formula is needed. One-sided exit layers also control the tube
at the variable radius used to place centers. -/
lemma tube_bound (m : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∀ {b : ℝ} (D : Sides m b) S, Usable S → Fits D S →
      ∀ r : ℝ, 0 < r → r ≤ b → vol (tube S r) ≤ M*r*D.H := by
  obtain ⟨P,hP,hnet⟩ := finite_net m 4
  let M : ℝ := 3^m*4*3^m
  refine ⟨1+P.card*M, by unfold M; positivity, ?_⟩
  intro b D S hs hf r hr hb
  let V := thickening r S
  have hu : Usable V := ⟨isOpen_thickening,hs.2.1.thickening,hs.2.2.thickening r⟩
  let f := fun z : X m => exits V (r • z)
  have hsub : tube S r ⊆ ⋃ z ∈ P, f z := by
    intro x hx
    have hxV := tube_thick hx
    obtain ⟨y,hy,hd⟩ := hx
    obtain ⟨n,hn⟩ := frontier_normal hs hy
    obtain ⟨z,hz,hzn⟩ := hnet ((4:ℝ) • n) (by simp [norm_smul,hn.1])
    have hz' := inner_dist hn.1 ((4:ℝ) • n) z
    rw [real_inner_smul_left,real_inner_self_eq_norm_sq,hn.1] at hz'
    refine mem_iUnion₂.mpr ⟨z,hz,hxV,hn.outside ?_⟩
    rw [inner_add_left,real_inner_smul_left]
    rw [dist_comm] at hd
    nlinarith [inner_dist hn.1 y x]
  have hb' : IsBounded (⋃ z ∈ P, f z) :=
    (isBounded_biUnion_finset _).mpr fun _ _ => exits_bd hu.2.1 _
  calc
    _ ≤ _ := vol_mono hsub hb'
    _ ≤ ∑ z ∈ P, vol (f z) := measureReal_biUnion_finset_le P f
    _ ≤ ∑ _z ∈ P, M*r*D.H := by
      apply Finset.sum_le_sum
      intro z hz
      have hz' : ‖r • z‖ ≤ r*4 := by
        rw [norm_smul, Real.norm_of_nonneg hr.le]
        exact mul_le_mul_of_nonneg_left (hP z hz) hr.le
      apply (exits_bound hu (hf.thick hb) (by positivity) hz').trans
      rw [Sides.H,Sides.size_scale,Sides.H]
      unfold M
      have h := D.pos
      field_simp
      linarith [D.size_pos]
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul]
      linarith [mul_pos hr D.H_pos]

lemma unit_tube (m : ℕ) : UnitTube m := by
  obtain ⟨M,hM,h⟩ := tube_bound m
  exact ⟨M,hM, fun hb D S hs hf => by simpa using h D S hs hf 1 one_pos hb⟩

/-- A second separating plane supplies a direction that exits the thickened
section on both sides. This argument works even at nearly opposing normals. -/
lemma bad_direction (hs : Usable S) (hR : 10 < R) (hρ : 0 < ρ) (hρ' : ρ < 1)
    (hx : x ∈ tube S R) (hbad : ¬ FlatAt S R ρ x) :
    ∃ q : X m, ‖q‖ ≤ (16*R/ρ)*(3*R+1) ∧
      ∀ z, dist q z < 1 → x ∈ thin (thickening R S) z := by
  have hxin := tube_thick hx
  obtain ⟨y,hy,hd⟩ := hx
  obtain ⟨n,hn⟩ := frontier_normal hs hy
  have hex : ∃ p ∈ ball x (2*R), ⟪p,n⟫ < ⟪y,n⟫ - ρ/2 ∧ p ∉ S := by
    by_contra! h
    refine hbad ⟨-n, -⟪y,n⟫, by simp [hn.1], ?_⟩
    intro z hz
    rw [inner_neg_right]
    exact ⟨fun h' => h z hz (by linarith), fun h' hz' => by linarith [hn.2 z hz']⟩
  obtain ⟨p,hp,hpn,hpo⟩ := hex
  obtain ⟨u,hu⟩ := supporting hs (ne_empty_iff_nonempty.mp (fun he => by simp [he] at hy)) hpo
  let d := p-y + (ρ/4) • u
  let l := 16*R/ρ
  have hR' : 0 < R := by linarith
  have hl : 0 < l := by unfold l; positivity
  have hlρ : l*ρ = 16*R := div_mul_cancel₀ _ hρ.ne'
  have hdn : ⟪d,n⟫ ≤ -(ρ/4) := by
    unfold d
    rw [inner_add_left,inner_sub_left,real_inner_smul_left]
    have hh := real_inner_le_norm u n
    rw [hu.1,hn.1] at hh
    nlinarith
  have hdu : ρ/4 ≤ ⟪d,u⟫ := by
    unfold d
    rw [inner_add_left,inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,hu.1]
    linarith [hu.2 y hy.1]
  rw [mem_ball] at hp
  refine ⟨l • d,?_,?_⟩
  · rw [norm_smul,Real.norm_of_nonneg hl.le]
    apply mul_le_mul_of_nonneg_left _ hl.le
    apply (norm_add_le _ _).trans
    rw [norm_smul,Real.norm_of_nonneg (by positivity),hu.1,← dist_eq_norm]
    linarith [dist_triangle p x y]
  intro z hz
  refine ⟨⟨hxin,hu.outside ?_⟩,⟨hxin,hn.outside ?_⟩⟩
  · have hh := inner_dist hu.1 (l • d) z
    rw [real_inner_smul_left] at hh
    rw [inner_add_left]
    linarith [mul_le_mul_of_nonneg_left hdu hl.le, inner_dist hu.1 p x]
  · have hh := inner_dist hn.1 z (l • d)
    rw [real_inner_smul_left,dist_comm] at hh
    rw [inner_add_left,inner_neg_left]
    rw [dist_comm] at hd
    linarith [mul_le_mul_of_nonneg_left hdn hl.le,inner_dist hn.1 y x]

lemma plane_exceptions (m : ℕ) (hv : 0 < v) : PlaneExceptions m v := by
  intro R ρ hR hρ hρ' η hη
  have hR' : 0 < R := by linarith
  let r := (16*R/ρ)*(3*R+1)
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨P,hP,hnet⟩ := finite_net m r
  let e := η/((P.card+1 : ℝ)*3^m)
  have he : 0 < e := by unfold e; positivity
  obtain ⟨K,hK⟩ := thin_bound (show 0 < v/(4*3^m) by positivity) hr he m
  refine ⟨max R (K/3),?_⟩
  intro b hb D S hs hf hbig
  let V := thickening R S
  have hu : Usable V := ⟨isOpen_thickening,hs.2.1.thickening,hs.2.2.thickening R⟩
  let D' := D.scale (show (0:ℝ) < 3 by norm_num)
  have hv' : v/(4*3^m) * D'.size ≤ vol V := by
    apply le_trans _ (vol_mono (self_subset_thickening hR' S) hu.2.1)
    apply le_trans _ hbig
    rw [show D'.size = _ from D.size_scale (show (0:ℝ) < 3 by norm_num)]
    apply le_of_eq
    field_simp
  have hx := hK (show K ≤ 3*b by linarith [le_max_right R (K/3)]) D' V hu
    (hf.thick ((le_max_left _ _).trans hb)) hv'
  refine ⟨⋃ z ∈ P, thin V z, P.measurableSet_biUnion (fun z _ => thin_meas hu z),
    (isBounded_biUnion_finset _).mpr (fun z _ => thin_bd hu z), ?_, ?_⟩
  · intro x hx' hn
    by_contra hbad
    obtain ⟨q,hq,hq'⟩ := bad_direction hs hR hρ hρ' hx' hbad
    obtain ⟨z,hz,hqz⟩ := hnet q hq
    exact hn (mem_iUnion₂.mpr ⟨z,hz,hq' z hqz⟩)
  · apply (measureReal_biUnion_finset_le P (thin V)).trans
    apply (Finset.sum_le_sum (s := P) (fun z hz => hx z (hP z hz))).trans
    rw [Finset.sum_const,nsmul_eq_mul]
    have hH : D'.H ≤ 3^m*D.H := by
      unfold Sides.H D'
      rw [Sides.size_scale]
      have h := D.pos
      field_simp
      linarith [D.size_pos]
    have hη' : (P.card+1 : ℝ)*3^m*e = η := by unfold e; field_simp
    have h := mul_le_mul_of_nonneg_left hH (show 0 ≤ ((P.card:ℝ)+1)*e by positivity)
    have hH' := D'.H_pos
    linarith only [h,mul_pos he hH',congrArg (· * D.H) hη']

end Packing.Boxes
