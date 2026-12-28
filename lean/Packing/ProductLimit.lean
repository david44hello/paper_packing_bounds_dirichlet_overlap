-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Derive the finite product deficit bound and the BaseCount statement of section 9.
module
public import Packing.Core
public import Packing.Base
public import Packing.ProductLimit.Comparison
public import Packing.ProductLimit.Spectrum

@[expose] public noncomputable section
open MeasureTheory Bornology Filter Set Topology
open scoped ENNReal
namespace Packing.ProductLimit
open Classical

variable {n r d : ℕ} {q R : ℝ} {B : Set (X n)}

/-- The two Weyl factors recombine without a dimension-dependent error. -/
theorem weyl_mul (n r : ℕ) : L r * Weyl ((r:ℝ)/2) n = L (n+r) := by
  have hr := Real.Gamma_pos_of_pos (show 0 < 1 + (r:ℝ)/2 by positivity)
  have hp : 0 < 4 * Real.pi := by positivity
  simp only [L, Weyl, add_zero, Real.Gamma_one, Nat.cast_add]
  rw [add_div, Real.rpow_add hp, show 1 + (r:ℝ)/2 + n/2 = 1 + ((n:ℝ)/2 + r/2) by ring]
  field_simp

theorem normalized_mean (r : ℕ) (hB : 0 < vol B) (hq : 0 < q) :
    L r * HeatDomain.rieszMean ((r:ℝ)/2) B (q^2) / (L (n+r) * (q^(n+r) * vol B)) =
      1 - gap B ((r:ℝ)/2) (q^2) / vol B := by
  have hL := L_pos r
  have hw := weyl_pos (show 0 ≤ (r:ℝ)/2 by positivity) n
  rw [gap, power n _ hq, show (n:ℝ) + 2*((r:ℝ)/2) = ((n+r : ℕ):ℝ) by push_cast; ring,
    Real.rpow_natCast, ← weyl_mul]
  field_simp
  ring

theorem point_box {A : Set (X 0)} (ha : A.Nonempty) (r : ℕ) (R : ℝ) :
    productBox A r R = cube (0+r) R := by
  have he : A = univ := by
    obtain ⟨x,hx⟩ := ha
    exact eq_univ_of_forall fun y => (Subsingleton.elim x y) ▸ hx
  ext x
  constructor
  · intro h i
    exact Fin.addCases (motive := fun i => x i ∈ Ioo 0 R) (fun j => Fin.elim0 j) h.2 i
  · intro h
    exact ⟨by rw [he]; trivial, fun j => h _⟩

theorem point_limit {A : Set (X 0)} (ha : A.Nonempty)
    (hr : 1 ≤ r) (hq : 0 < q) :
    Tendsto (fun R : ℝ => N (productBox A r R) (q^2) / R^r) atTop (𝓝 (L r * q^r)) := by
  simp_rw [point_box ha]
  have h := cube_limit (r := 0+r) (by omega) hq
  simpa only [Nat.zero_add] using h

/-- The upper estimate holds before passing to the limit, for every R > 0. -/
theorem finite_bound (hm : Means32)
    (h : n+r=d) (hr : 1 ≤ r) (ho : IsOpen B) (hb : IsBounded B) (hne : B.Nonempty)
    (hq : 0 < q) (hp : r=1 → ∀ E : ℝ, 0 < E → E ≤ q^2 → polyaAt B E) (hR : 0 < R) :
    N (boxIn h B R) (q^2) / (L d * (q^d * vol (boxIn h B R))) ≤
      1 - factor d * baseDeficit B q := by
  subst d
  rw [boxIn]
  by_cases hn : n = 0
  · subst n
    have hr' : 1 ≤ 0+r := by omega
    rw [point_box hne, cube_vol _ hR, cube_count hr' hq hR,
      baseDeficit, ite_eq_left rfl, mul_zero, sub_zero, div_le_one (by have := L_pos (0+r); positivity)]
    exact (modes_le hr' (mul_pos hR hq).le).trans_eq (by rw [mul_pow, mul_comm (R ^ (0+r))])
  have hn' : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
  have hv := vol_pos ho hb hne
  have hl := L_pos (n+r)
  rw [box_volume r ho hR, baseDeficit, ite_eq_right hn]
  calc
    _ = N (productBox B r R) (q^2) / R^r / (L (n+r) * (q^(n+r) * vol B)) := by
      field_simp
    _ ≤ L r * HeatDomain.rieszMean ((r:ℝ)/2) B (q^2) / (L (n+r) * (q^(n+r) * vol B)) :=
      div_le_div_of_nonneg_right (product_le hn' hr ho hb hne q hR) (by positivity)
    _ = 1 - gap B ((r:ℝ)/2) (q^2) / vol B := normalized_mean _ hv hq
    _ ≤ _ := by
      rw [← mul_div_assoc]
      exact sub_le_sub_left (div_le_div_of_nonneg_right
        (gap_bound hm hn' hr ho hb hne hq hp) hv.le) _

/-- the packing paper, version 1, §9, lines 1725–1744. The result in fact works for d = 1 as well. -/
theorem baseCount (hm : Means32) (d : ℕ) : BaseCount d := by
  refine ⟨factor d, factor_pos d, ?_⟩
  intro n r h hr B ho hb hne q hq hp ε hε
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
  exact (finite_bound hm h hr ho hb hne hq hp hR).trans (le_add_of_nonneg_right hε.le)

end Packing.ProductLimit
