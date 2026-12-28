-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Unfold reciprocal lattice sums by partitioning the phase space into translated cells.
module
public import Packing.Core
public import Packing.Product.Matrix

@[expose] public noncomputable section
open MeasureTheory Set Filter
namespace Packing.Product

local instance cellMeasure : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance cellProb : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {n r : ℕ}

def cell (l : Lattice r) := {y : Fin r → ℝ | ∀ j, y j ∈ Ioc (l j : ℝ) (l j + 1)}

theorem cell_meas (l : Lattice r) : MeasurableSet (cell l) :=
  MeasurableSet.univ_pi' (fun _ => measurableSet_Ioc)

theorem cell_index {l : Lattice r} {y : Fin r → ℝ} (hy : y ∈ cell l) :
    l = fun j => ⌈y j⌉ - 1 := by
  funext j
  have h := hy j
  exact (eq_sub_iff_add_eq.mpr
    (show l j + 1 = ⌈y j⌉ from le_antisymm
      (Int.add_one_le_iff.mpr (Int.lt_ceil.mpr h.1))
      (Int.ceil_le.mpr (by push_cast; exact h.2))))

theorem cell_disjoint (r : ℕ) : Pairwise (fun a b : Lattice r => Disjoint (cell a) (cell b)) :=
  fun _ _ h => Set.disjoint_left.mpr (fun _ h1 h2 =>
    h ((cell_index h1).trans (cell_index h2).symm))

theorem all_cells (r : ℕ) : (⋃ l : Lattice r, cell l) = univ := by
  refine eq_univ_of_forall (fun y => mem_iUnion.mpr ⟨fun j => ⌈y j⌉ - 1, ?_⟩)
  intro j
  simp only [mem_Ioc, Int.cast_sub, Int.cast_one]
  constructor <;> linarith [Int.le_ceil (y j), Int.ceil_lt_add_one (y j)]

theorem cell_integrals (g : (Fin r → ℝ) → ℝ) (hg : Integrable g) :
    HasSum (fun l : Lattice r => ∫ y in cell l, g y) (∫ y, g y) := by
  have h := hasSum_integral_iUnion (cell_meas (r := r)) (cell_disjoint r)
    (hg.integrableOn (s := ⋃ l : Lattice r, cell l))
  simpa only [all_cells, setIntegral_univ] using h

namespace Drum

variable (P : Drum n r)
def scale := 2 * Real.pi / (P.k * P.R)
theorem scale_pos : 0 < P.scale :=
  div_pos (mul_pos two_pos Real.pi_pos) (mul_pos P.hk P.hR)

theorem add_freq (θ : Torus r) (p l : Lattice r) :
    P.momentum θ (p - l) = P.momentum θ p - P.freq l := by
  ext j
  simp [momentum, freq]
  ring

theorem on_cell (l : Lattice r) (y : Fin r → ℝ) (hy : y ∈ cell l) :
    P.momentum (fun j => y j) l = P.scale • WithLp.toLp 2 y := by
  ext j
  have hz : ((l j : ℝ) : UnitAddCircle) = 0 :=
    (AddCircle.coe_eq_zero_iff 1).mpr ⟨l j, by simp⟩
  have hj := hy j
  have h' : y j - (l j : ℝ) ∈ Ioc 0 (0 + (1:ℝ)) :=
    ⟨by linarith [hj.1], by linarith [hj.2]⟩
  have eq := AddCircle.equivIoc_coe_eq h'
  rw [AddCircle.coe_sub, hz, sub_zero] at eq
  simp [momentum, scale, eq]

theorem momentum_meas (l : Lattice r) : Measurable (fun θ => P.momentum θ l) := by
  have h : Measurable (fun θ : Torus r => fun j =>
      (AddCircle.equivIoc 1 0 (θ j)).val) :=
    measurable_subtypeVal.comp (UnitAddTorus.measurableEquivPiIoc (fun _ => 0)).measurable
  exact (PiLp.volume_preserving_toLp (Fin r)).measurable.comp
    (Measurable.of_eval (f := fun θ : Torus r => fun j =>
      P.scale * ((AddCircle.equivIoc 1 0 (θ j)).val + (l j : ℝ)))
      (fun j => measurable_const.mul (((measurable_pi_apply j).comp h).add measurable_const)))

theorem unfold_cells {f : X r → ℝ} (hf : Integrable f) :
    HasSum (fun l : Lattice r => ∫ θ, f (P.momentum θ l))
      (P.Q / (2 * Real.pi)^r * ∫ x, f x) := by
  let g := fun x : X r => f (P.scale • x)
  have hg : Integrable g := hf.comp_smul P.scale_pos.ne'
  have hp := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin r)).symm
  have h := cell_integrals _ (hp.integrable_comp_of_integrable hg)
  simp only [Function.comp_apply] at h
  rw [hp.integral_comp' g] at h
  have h' : (∫ x, g x) = P.Q / (2 * Real.pi)^r * ∫ x, f x := by
    unfold g
    rw [Measure.integral_comp_smul_of_nonneg volume f P.scale (hR := P.scale_pos.le),
      finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul, scale, div_pow, inv_div]
    rfl
  rw [← h']
  refine h.congr_fun ?_
  intro l
  rw [UnitAddTorus.integral_preimage (a := fun j => (l j : ℝ))]
  exact setIntegral_congr_fun (cell_meas l) (fun y hy => by rw [P.on_cell l y hy]; rfl)

end Drum



structure Test (f : X r → ℝ) : Prop where
  meas : Measurable f
  bound : ∀ p, 0 ≤ f p ∧ f p ≤ 1
  supp : ∃ R : ℝ, ∀ p, R < ‖p‖ → f p = 0

theorem Test.integrable {f : X r → ℝ} (hf : Test f) : Integrable f := by
  obtain ⟨R,hR⟩ := hf.supp
  have hc : Integrable ((Metric.closedBall (0 : X r) R).indicator (fun _ => (1 : ℝ))) :=
    (integrable_indicator_iff measurableSet_closedBall).mpr
      (integrableOn_const (Metric.isBounded_closedBall.measure_lt_top.ne))
  apply hc.mono' hf.meas.aestronglyMeasurable
  filter_upwards with p
  rw [Real.norm_of_nonneg (hf.bound p).1]
  by_cases h : p ∈ Metric.closedBall (0 : X r) R
  · rw [indicator_of_mem h]
    exact (hf.bound p).2
  rw [indicator_of_notMem h, hR p (by simpa [Metric.mem_closedBall] using h)]

theorem Drum.periodize (P : Drum n r) {f : X r → ℝ} (hf : Test f)
    (g : Torus r → ℝ) (h : ∀ θ, HasSum (fun p => f (P.momentum θ p)) (g θ)) :
    Integrable g ∧ (∫ θ, g θ) = P.Q / (2*Real.pi)^r * ∫ x, f x := by
  let F := fun p θ => f (P.momentum θ p)
  have hi (p) : Integrable (F p) :=
    (integrable_const (1:ℝ)).mono' (hf.meas.comp (P.momentum_meas p)).aestronglyMeasurable
      (ae_of_all _ fun θ => by
        rw [Real.norm_of_nonneg (hf.bound _).1]
        exact (hf.bound _).2)
  have hn (p θ) : 0 ≤ F p θ := (hf.bound _).1
  have he : g = fun θ => ∑' p, F p θ := funext fun θ => (h θ).tsum_eq.symm
  have hu := P.unfold_cells hf.integrable
  rw [he]
  refine ⟨(sum_mean F hi hn (fun s =>
    sum_le_hasSum s (fun p _ => integral_nonneg (hn p)) hu)).1, ?_⟩
  have hn' (p θ) : ‖F p θ‖ = F p θ := Real.norm_of_nonneg (hn p θ)
  exact (integral_tsum_of_summable_integral_norm hi
    (by simpa only [hn'] using hu.summable)).symm.trans hu.tsum_eq


theorem row_sum (E : Mode r → ℝ) (t : ℝ) (S : Finset (Mode r)) (x : Index r)
    (g : Lattice r → ℝ)
    (hg : ∀ p, g p = if (x.2.1,p) ∈ S then (weight t (E (x.2.2,p-x.1)))⁻¹ else 0) :
    HasSum g (block E t S x) := by
  let T := S.filter fun a => a.1 = x.2.1
  have H : HasSum g (∑ p ∈ T.image Prod.snd, g p) := by
    refine hasSum_sum_of_ne_finset_zero ?_
    intro p hp
    rw [hg, ite_eq_right]
    exact fun h => hp (Finset.mem_image.mpr ⟨(x.2.1,p), Finset.mem_filter.mpr ⟨h,rfl⟩,rfl⟩)
  have inj : InjOn Prod.snd (T : Set (Mode r)) := by
    intro a ha b hb heq
    exact Prod.ext ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm) heq
  rw [Finset.sum_image inj] at H
  unfold block rowKernel
  rw [← Finset.sum_filter]
  convert H using 1
  exact Finset.sum_congr rfl (fun a ha => by
    obtain ⟨hh, hi⟩ := Finset.mem_filter.mp ha
    rw [hg, ← hi, Prod.mk.eta, ite_eq_left hh])

def shifted (t a b : ℝ) (l : X r) : X r → ℝ :=
  (shellSet t a r).indicator fun p => (weight t (‖p-l‖ ^ 2 + b))⁻¹

theorem shell_meas (t a : ℝ) (r : ℕ) : MeasurableSet (shellSet t a r) := by
  change MeasurableSet ((fun p : X r => ‖p‖ ^ 2 + a) ⁻¹' Icc (1-5*t) (1+8*t))
  exact measurableSet_Icc.preimage (by fun_prop)

theorem shifted_test {t a b : ℝ} (ht : 0 < t) (l : X r) : Test (shifted t a b l) := by
  have hm := shell_meas t a r
  constructor
  · exact Measurable.indicator (by unfold weight; fun_prop) hm
  · intro p
    unfold shifted
    by_cases h : p ∈ shellSet t a r
    · rw [indicator_of_mem h]
      exact ⟨(inv_pos.mpr (weight_pos ht _)).le, inv_le_one_of_one_le₀
        (le_add_of_nonneg_right (by positivity))⟩
    · simp [indicator_of_notMem h]
  · refine ⟨Real.sqrt (1+8*t-a), fun p hp => indicator_of_notMem ?_ _⟩
    intro hm
    exact (not_lt_of_ge (Real.le_sqrt_of_sq_le (by linarith [hm.2]))) hp


open Classical in
theorem Removal.block_integral {P : Drum n r} {M : Modes P} {t e : ℝ} (U : Removal M e t)
    (ht : 0 < t) (x : Index r) :
    Integrable (fun θ => block (P.energy θ) t (U.out θ) x) ∧
    (∫ θ, block (P.energy θ) t (U.out θ) x) =
    if radiusOK r e (P.eig x.2.1) ∧ P.eig x.2.1 ≤ 1 + 8*t then
      P.Q / (2*Real.pi)^r * angular r t (P.eig x.2.1) (P.eig x.2.2) (P.freq x.1)
    else 0 := by
  split
  · next hx =>
      have hf := shifted_test (a := P.eig x.2.1) (b := P.eig x.2.2) ht (P.freq x.1)
      have h : ∀ θ, HasSum (fun p => shifted t (P.eig x.2.1) (P.eig x.2.2) (P.freq x.1)
          (P.momentum θ p)) (block (P.energy θ) t (U.out θ) x) := by
        intro θ
        refine row_sum _ _ _ _ _ (fun p => ?_)
        simp only [shifted, indicator_apply, U.out_mem, Drum.energy, P.add_freq,
          shellSet, mem_ofPred_eq, hx.1, true_and, add_comm (P.eig _)]
      have hp := P.periodize hf _ h
      have hm := shell_meas t (P.eig x.2.1) r
      simpa only [shifted, integral_indicator hm, angular] using hp
  · next hx =>
      have hz (θ : Torus r) : block (P.energy θ) t (U.out θ) x = 0 := by
        refine Finset.sum_eq_zero fun a ha => ?_
        rw [rowKernel, ite_eq_right]
        intro he
        apply hx
        rw [← he]
        have hs := (U.out_mem θ a).mp ha
        exact ⟨hs.1, (le_add_of_nonneg_right (sq_nonneg _)).trans hs.2.2⟩
      simp [hz]

theorem Removal.unfoldPhase {P : Drum n r} {M : Modes P} {t e : ℝ} (U : Removal M e t)
    (ht : 0 < t) : Unfold U :=
  ⟨fun x => (U.block_integral ht x).1, fun x => (U.block_integral ht x).2⟩

end Packing.Product
