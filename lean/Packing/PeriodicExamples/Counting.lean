-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Packing.Core

@[expose] public noncomputable section
open MeasureTheory Bornology Filter Set Topology
open scoped Pointwise
namespace Packing.Periodic

open scoped ENNReal
variable {d r : ℕ}

lemma shift_image (S : Set (X d)) (x : X d) :
    shift S x = IsometryEquiv.addRight x '' S := by
  ext y
  constructor
  · exact fun hy => ⟨y - x, hy, sub_add_cancel y x⟩
  · rintro ⟨z,hz,rfl⟩
    change z + x - x ∈ S
    simpa using hz

lemma shift_vol (S : Set (X d)) (x : X d) : vol (shift S x) = vol S := by
  have he : shift S x = (fun y => y + -x) ⁻¹' S := by
    ext y
    simp [shift, sub_eq_add_neg]
  rw [he, vol, measure_preimage_add_right]
  rfl

/-- The open cube after removing a margin from every face. Negative margins enlarge it. -/
def window (r : ℕ) (R a : ℝ) : Set (X r) := {x | ∀ i, x i ∈ Ioo a (R-a)}

lemma window_bd (r : ℕ) (R a : ℝ) : IsBounded (window r R a) := by
  let K : Set (Fin r → ℝ) := Icc (fun _ => a) (fun _ => R-a)
  have hc : IsCompact (WithLp.toLp 2 '' K) :=
    isCompact_Icc.image (PiLp.continuous_toLp 2 _)
  exact hc.isBounded.subset fun x hx =>
    ⟨x.ofLp, ⟨fun i => (hx i).1.le, fun i => (hx i).2.le⟩, rfl⟩

lemma window_vol (r : ℕ) {R a : ℝ} (h : 2*a ≤ R) :
    vol (window r R a) = (R - 2*a)^r := by
  let K : Set (Fin r → ℝ) := univ.pi (fun _ => Ioo a (R-a))
  have hm : MeasurableSet K := MeasurableSet.univ_pi fun _ => measurableSet_Ioo
  have he : window r R a = WithLp.ofLp ⁻¹' K := by ext x; simp [window,K,Set.pi]
  rw [vol, he, (PiLp.volume_preserving_ofLp (Fin r)).measure_preimage hm.nullMeasurableSet]
  have hh := Real.volume_pi_Ioo_toReal (a := fun _ : Fin r => a)
    (b := fun _ => R-a) (fun _ => by linarith)
  simpa [K, show R-a-a = R - 2*a by ring] using hh

lemma coord_bound {S : Set (X d)} (hb : IsBounded S) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ S, ∀ i, -c ≤ x i ∧ x i ≤ c := by
  obtain ⟨c,hc⟩ := (Metric.isBounded_iff_subset_closedBall (0 : X d)).mp hb
  refine ⟨max c 1, lt_of_lt_of_le one_pos (le_max_right _ _), fun x hx i => ?_⟩
  have hn : ‖x‖ ≤ c := by simpa [Metric.mem_closedBall] using hc hx
  apply abs_le.mp
  rw [← Real.norm_eq_abs]
  exact (PiLp.norm_apply_le x i).trans (hn.trans (le_max_left _ _))

abbrev Basis (r : ℕ) := Module.Basis (Fin r) ℝ (X r)
abbrev lattice (b : Basis r) := Submodule.span ℤ (range b)
abbrev covol (b : Basis r) := ZLattice.covolume (lattice b) volume

variable (b : Basis r)

lemma covol_pos : 0 < covol b := ZLattice.covolume_pos (lattice b) volume

lemma covol_eq : covol b = vol (ZSpan.fundamentalDomain b) :=
  ZLattice.covolume_eq_measure_fundamentalDomain (lattice b) volume
    (ZSpan.isAddFundamentalDomain b volume)

def cells (s : Finset (lattice b)) :=
  ⋃ z ∈ s, shift (ZSpan.fundamentalDomain b) (z : X r)

lemma cells_volume (s : Finset (lattice b)) :
    vol (cells b s) = (s.card : ℝ) * covol b := by
  have hd : (s : Set (lattice b)).PairwiseDisjoint
      (fun z => shift (ZSpan.fundamentalDomain b) (z : X r)) := by
    intro z _ w _ hne
    apply disjoint_left.mpr
    intro x hz hw
    have hp (u : lattice b) (h : x ∈ shift (ZSpan.fundamentalDomain b) (u : X r)) :
        (-u) +ᵥ x ∈ ZSpan.fundamentalDomain b := by
      change -(u : X r) + x ∈ ZSpan.fundamentalDomain b
      rw [add_comm, ← sub_eq_add_neg]
      exact h
    exact hne (neg_injective ((ZSpan.exist_unique_vadd_mem_fundamentalDomain b x).unique
      (hp z hz) (hp w hw)))
  have hm (z : lattice b) (_ : z ∈ s) :
      MeasurableSet (shift (ZSpan.fundamentalDomain b) (z : X r)) :=
    (ZSpan.fundamentalDomain_measurableSet b).preimage (measurable_id.sub measurable_const)
  have hf (z : lattice b) (_ : z ∈ s) :
      volume (shift (ZSpan.fundamentalDomain b) (z : X r)) ≠ ∞ := by
    rw [shift_image]
    exact ((IsometryEquiv.addRight (z : X r)).isometry.lipschitzWith.isBounded_image
      (ZSpan.fundamentalDomain_isBounded b)).measure_lt_top.ne
  change volume.real (cells b s) = _
  rw [cells, measureReal_biUnion_finset hd hm hf, covol_eq]
  change (∑ z ∈ s, vol (shift (ZSpan.fundamentalDomain b) (z : X r))) = _
  simp [shift_vol]

lemma cells_inside {R a c : ℝ}
    (hc : ∀ x ∈ ZSpan.fundamentalDomain b, ∀ i, -c ≤ x i ∧ x i ≤ c)
    {s : Finset (lattice b)} (hs : ∀ z ∈ s, (z : X r) ∈ window r R a) :
    cells b s ⊆ window r R (a-c) := by
  intro x hx i
  obtain ⟨z,hz,hx⟩ := mem_iUnion₂.mp hx
  have he := hc (x - (z : X r)) hx i
  change -c ≤ x i - (z : X r) i ∧ x i - (z : X r) i ≤ c at he
  have hz' := hs z hz i
  exact ⟨by linarith [hz'.1], by linarith [hz'.2]⟩

lemma finite_window (R a : ℝ) :
    {z : lattice b | (z : X r) ∈ window r R a}.Finite := by
  obtain ⟨c,_,hc⟩ := coord_bound (ZSpan.fundamentalDomain_isBounded b)
  obtain ⟨n,hn⟩ := exists_nat_gt (vol (window r R (a-c)) / covol b)
  by_contra hi
  obtain ⟨s,hs,he⟩ := Set.Infinite.exists_subset_card_eq hi n
  have h := measureReal_mono (μ := volume)
    (cells_inside b hc (R := R) (a := a) (s := s) fun _ hz => hs hz)
    (window_bd _ _ _).measure_lt_top.ne
  change vol (cells b s) ≤ vol _ at h
  rw [cells_volume, he] at h
  exact hn.not_ge ((le_div_iff₀ (covol_pos b)).mpr h)

/-- The lattice points whose distances to all end faces exceed the given margin. -/
def points (R a : ℝ) := (finite_window b R a).toFinset

@[simp] lemma mem_points (R a : ℝ) (z : lattice b) :
    z ∈ points b R a ↔ (z : X r) ∈ window r R a := Set.Finite.mem_toFinset _

lemma inside_cells {R a c : ℝ}
    (hc : ∀ x ∈ ZSpan.fundamentalDomain b, ∀ i, -c ≤ x i ∧ x i ≤ c) :
    window r R (a+c) ⊆ cells b (points b R a) := by
  intro x hx
  let z := ZSpan.floor b x
  have hz : x - (z : X r) ∈ ZSpan.fundamentalDomain b :=
    ZSpan.fract_mem_fundamentalDomain b x
  refine mem_iUnion₂.mpr ⟨z,(mem_points _ _ _ _).mpr ?_,hz⟩
  intro i
  have he := hc _ hz i
  change -c ≤ x i - (z : X r) i ∧ x i - (z : X r) i ≤ c at he
  exact ⟨by linarith [(hx i).1], by linarith [(hx i).2]⟩

/-- Explicit comparison with two cubes. The thickness is independent of the side length. -/
lemma count_bounds (a : ℝ) : ∃ c : ℝ, 0 < c ∧ ∀ᶠ R : ℝ in atTop,
    (R - 2*(a+c))^r ≤ ((points b R a).card : ℝ) * covol b ∧
    ((points b R a).card : ℝ) * covol b ≤ (R - 2*(a-c))^r := by
  obtain ⟨c,hp,hc⟩ := coord_bound (ZSpan.fundamentalDomain_isBounded b)
  refine ⟨c,hp,?_⟩
  filter_upwards [eventually_ge_atTop (2*(a+c))] with R hR
  have hi := cells_inside b hc (R := R) (a := a) (s := points b R a)
    (fun z hz => (mem_points b R a z).mp hz)
  rw [← cells_volume, ← window_vol r hR, ← window_vol r (show 2*(a-c) ≤ R by linarith)]
  exact ⟨measureReal_mono (inside_cells b hc) ((window_bd _ _ _).subset hi).measure_lt_top.ne,
    measureReal_mono hi (window_bd _ _ _).measure_lt_top.ne⟩

private lemma window_limit (r : ℕ) (t : ℝ) :
    Tendsto (fun R : ℝ => (R-t)^r / R^r) atTop (𝓝 1) := by
  have h : Tendsto (fun R : ℝ => (1-t/R)^r) atTop (𝓝 ((1-0)^r)) :=
    (tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_id)).pow r
  rw [sub_zero, one_pow] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  rw [← div_pow, sub_div, div_self hR.ne']

/-- The number of lattice points per unit volume tends to the reciprocal covolume,
even after any fixed displacement of the end faces. -/
theorem count_limit (a : ℝ) :
    Tendsto (fun R : ℝ => ((points b R a).card : ℝ) / R^r) atTop (𝓝 (1 / covol b)) := by
  obtain ⟨c,_,h⟩ := count_bounds b a
  have ht : Tendsto (fun R : ℝ => ((points b R a).card : ℝ) * covol b / R^r)
      atTop (𝓝 1) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (window_limit r (2*(a+c))) (window_limit r (2*(a-c)))
    · filter_upwards [h,eventually_gt_atTop (0 : ℝ)] with R hR hp
      exact div_le_div_of_nonneg_right hR.1 (pow_pos hp r).le
    · filter_upwards [h,eventually_gt_atTop (0 : ℝ)] with R hR hp
      exact div_le_div_of_nonneg_right hR.2 (pow_pos hp r).le
  apply (ht.div_const (covol b)).congr'
  filter_upwards with R
  rw [div_right_comm, mul_div_cancel_right₀ _ (covol_pos b).ne']

end Packing.Periodic
