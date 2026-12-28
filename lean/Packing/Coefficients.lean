-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Packing.Average

@[expose] public noncomputable section
open MeasureTheory Bornology Filter Set Topology
open scoped Function
namespace Packing

namespace Lines
variable {d : ℕ} {U : Set (X d)} {e : X d} {s : ℝ}

def full (U : Set (X d)) (e x : X d) := -left U e x
def cut (U : Set (X d)) (e : X d) (s : ℝ) (x : X d) :=
  min (full U e x) (s*chordLength U e x*right U e x)
def slope (U : Set (X d)) (e : X d) (s : ℝ) (x : X d) :=
  if full U e x ≤ s*chordLength U e x*right U e x then (1:ℝ) else -(s*chordLength U e x)

/-- A scalar coefficient with a uniform bound on the finite-volume open set. -/
structure Controlled (U : Set (X d)) (g : X d → ℝ) : Prop where
  meas : Measurable g
  bound : ∃ C : ℝ, ∀ x ∈ U, ‖g x‖ ≤ C

namespace Controlled
variable {g h : X d → ℝ}

theorem sub (hg : Controlled U g) (hh : Controlled U h) : Controlled U (fun x => g x-h x) := by
  obtain ⟨C,hC⟩ := hg.bound
  obtain ⟨D,hD⟩ := hh.bound
  exact ⟨hg.meas.sub hh.meas,C+D, fun x hx =>
    (norm_sub_le _ _).trans (add_le_add (hC x hx) (hD x hx))⟩

theorem sq (hg : Controlled U g) : Controlled U (fun x => (g x)^2) := by
  obtain ⟨C,hC⟩ := hg.bound
  exact ⟨hg.meas.pow_const 2,C^2, fun x hx => by
    rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hC x hx) 2⟩

theorem memLp (hg : Controlled U g) (ho : IsOpen U) (hb : IsBounded U) (p : ENNReal) :
    MemLp g p (volume.restrict U) := by
  have : IsFiniteMeasure (volume.restrict U) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  obtain ⟨C,hC⟩ := hg.bound
  exact MemLp.of_bound hg.meas.aestronglyMeasurable C
    ((ae_restrict_mem ho.measurableSet).mono hC)

theorem integrable (hg : Controlled U g) (ho : IsOpen U) (hb : IsBounded U) :
    IntegrableOn g U := memLp_one_iff_integrable.mp (hg.memLp ho hb 1)

theorem smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hg : Controlled U g) (ho : IsOpen U) (hb : IsBounded U)
    {v : X d → E} (hv : Continuous v) : IntegrableOn (fun x => g x • v x) U := by
  obtain ⟨C,hC⟩ := hg.bound
  have hi : IntegrableOn v U := (hv.continuousOn.integrableOn_compact
    hb.isCompact_closure).mono_set subset_closure
  apply (hi.norm.const_mul C).mono' (hg.meas.aestronglyMeasurable.smul hv.aestronglyMeasurable)
  filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
  change ‖g x • v x‖ ≤ C * ‖v x‖
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right (hC x hx) (norm_nonneg _)

end Controlled

theorem ranges (ho : IsOpen U) (hb : IsBounded U) (he : ‖e‖ = 1) {x : X d} (hx : x ∈ U) :
    0 < full U e x ∧ full U e x ≤ chordLength U e x := by
  have h := endpoints ho hb he hx
  rw [full,length_eq ho hb he hx]
  constructor <;> linarith

theorem full_control (ho : IsOpen U) (hb : IsBounded U) (he : ‖e‖ = 1) :
    Controlled U (full U e) := by
  refine ⟨(left_meas ho hb he).neg,Metric.diam U, fun x hx => ?_⟩
  have h := ranges ho hb he hx
  rw [Real.norm_of_nonneg h.1.le]
  exact h.2.trans (chordLength_le_diam hb he x)

theorem cut_control (ho : IsOpen U) (hb : IsBounded U) (he : ‖e‖ = 1) (hs : 0 < s) :
    Controlled U (cut U e s) := by
  have hc := (measurable_const (a := s)).mul (measurable_chordLength ho hb he)
  refine ⟨(full_control ho hb he).meas.min (hc.mul (right_meas ho hb he)),Metric.diam U,?_⟩
  intro x hx
  have h := ranges ho hb he hx
  unfold cut
  rw [Real.norm_of_nonneg (le_min h.1.le (mul_nonneg
    (mul_nonneg hs.le (chordLength_nonneg _ _ _)) (right_nonneg ho hb he x)))]
  exact (min_le_left _ _).trans (h.2.trans (chordLength_le_diam hb he x))

theorem slope_control (ho : IsOpen U) (hb : IsBounded U) (he : ‖e‖ = 1) (hs : 0 < s) :
    Controlled U (slope U e s) := by
  have hc := (measurable_const (a := s)).mul (measurable_chordLength ho hb he)
  have hm := measurableSet_le (full_control ho hb he).meas (hc.mul (right_meas ho hb he))
  refine ⟨Measurable.ite hm measurable_const hc.neg,max 1 (s*Metric.diam U),?_⟩
  intro x _
  unfold slope
  split
  · rw [norm_one]; exact le_max_left _ _
  · rw [norm_neg,Real.norm_of_nonneg (mul_nonneg hs.le (chordLength_nonneg _ _ _))]
    exact (mul_le_mul_of_nonneg_left (chordLength_le_diam hb he _) hs.le).trans (le_max_right _ _)

end Lines
end Packing
