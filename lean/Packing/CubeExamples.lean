-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Packing.RepeatedTrials.Tiling
public import Packing.ProductLimit
public import Packing.Companion.Results

@[expose] public noncomputable section
open MeasureTheory Bornology Filter Set Topology
open scoped Function
namespace Packing
open RepeatedTrials
variable {d m : ℕ} {U : Set (X d)} {k ρ : ℝ}

/-- Strictness in the classical packing bound for every positive frequency. -/
theorem strict_packing (hd : 2 ≤ d) (ho : IsOpen U) (hb : IsBounded U) (hn : U.Nonempty)
    (hp : cubeDensity U ρ) (hk : 0 < k) :
    ρ * N U (k^2) < L d * k^d * vol U := by
  obtain ⟨c,hc,h⟩ := (Companion.first hd).2
  have hv := vol_pos ho hb hn
  have hm : 0 ≤ torsionArg U k := div_nonneg
    (mul_nonneg (sq_nonneg _) (torsion_nonneg U)) hv.le
  have hg := (gain_ranges d hm).1.1
  exact (div_lt_one (mul_pos (mul_pos (L_pos d) (pow_pos hk d)) hv)).mp
    ((h U ho hb hn ρ hp k hk).trans_lt (sub_lt_self _ (mul_pos hc hg)))

theorem overlap_of_disjoint {P : Fin m → Set (X d)} (h : Pairwise (Disjoint on P)) :
    overlap P ⊥ = 0 := by
  have he (i : Fin m) : affected P ⊥ i = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro x ⟨hx,j,z,hz,hij,hx'⟩
    have hz' : z = 0 := by simpa using hz
    have hj : j ≠ i := hij.resolve_right (not_not.mpr hz')
    apply disjoint_left.mp (h hj) _ hx
    simpa [shift,hz'] using hx'
  simp [overlap,he,vol]

private theorem frequent_cubes (d : ℕ) :
    ∃ᶠ R in atTop, 0 < R ∧ ∃ m, Nonempty (Tiles (cube d 1) (cube d 1) R m) := by
  have ho := cube_open d 1
  apply tiles ⟨ho,ho,cube_bounded d 1,Subset.rfl,by simp [cube_vol d one_pos]⟩
  exact ⟨1,one_pos,IsometryEquiv.refl _,(Set.image_id _).symm⟩

/-- The packing hypothesis can hold at density one with a nonempty domain.
At other side lengths the number of placed copies may be zero. -/
theorem unit_density (d : ℕ) : cubeDensity (cube d 1) 1 := by
  classical
  let U := cube d 1
  let T (R : ℝ) := ∃ n, Nonempty (Tiles U U R n)
  let m (R : ℝ) := if h : T R then h.choose else 0
  have tile (R) (h : T R) : Nonempty (Tiles U U R (m R)) := by
    rw [show m R = h.choose by simp [m,h]]
    exact h.choose_spec
  refine ⟨m,?_,?_⟩
  · intro R _
    by_cases h : T R
    · obtain ⟨P⟩ := tile R h
      exact ⟨P.part,fun i => ⟨P.inside i,P.move i,rfl⟩,P.disjoint⟩
    · rw [show m R = 0 by simp [m,h]]
      exact ⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  let f R := (m R:ℝ)*vol U/R^d
  have equal (R) (hr : 0 < R) (h : T R) : f R = 1 := by
    obtain ⟨P⟩ := tile R h
    exact (div_eq_one_iff_eq (pow_pos hr d).ne').mpr P.vol_eq.symm
  have ub : ∀ᶠ R in atTop, f R ≤ 1 := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
    by_cases h : T R
    · exact (equal R hR h).le
    · simp [f,m,h]
  have lb : IsBoundedUnder (· ≥ ·) atTop f := by
    refine ⟨0,?_⟩
    change ∀ᶠ R in atTop, 0 ≤ f R
    filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg) (pow_pos hR d).le
  change (1:ℝ) = limsup f atTop
  exact le_antisymm (le_limsup_of_frequently_le
    ((frequent_cubes d).mono fun R h => (equal R h.1 h.2).ge) ⟨1,ub⟩)
    (limsup_le_of_le lb.isCoboundedUnder_le ub)

private theorem as_box {a : ℕ} (h : 0+d=a) (R : ℝ) :
    boxIn h (cube 0 1) R = cube a R := by
  subst a
  exact ProductLimit.point_box (cube_nonempty 0 one_pos) d R

/-- Unit cubes also give a product configuration with the zero-dimensional
base, density one, and overlap zero. -/
theorem unit_config (hd : 1 ≤ d) : Config (cube d 1) (cube 0 1) d 1 0 := by
  refine ⟨cube_open d _,cube_bounded d _,cube_nonempty d one_pos,
    cube_open 0 _,cube_bounded 0 _,cube_nonempty 0 one_pos,hd,by norm_num,by norm_num,?_⟩
  have hh (j : ℕ) := ((frequent_cubes d).and_eventually (eventually_ge_atTop (j:ℝ))).exists
  choose R hR using hh
  choose m data using fun j => (hR j).1.2
  have ht : Tendsto R atTop atTop := tendsto_atTop_mono (fun j => (hR j).2)
    tendsto_natCast_atTop_atTop
  refine ⟨zero_add d,R,m,fun j => (hR j).1.1,ht,?_,?_⟩
  · intro j
    obtain ⟨P⟩ := data j
    rw [as_box]
    exact ⟨P.part,fun i => ⟨P.inside i,P.move i,rfl⟩,fun _ => (overlap_of_disjoint P.disjoint).le⟩
  · apply tendsto_const_nhds.congr'
    filter_upwards with j
    obtain ⟨P⟩ := data j
    rw [cube_vol 0 one_pos,pow_zero,mul_one,← P.vol_eq,div_self (pow_pos (hR j).1.1 d).ne']

end Packing
