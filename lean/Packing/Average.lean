-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Packing.Endpoints

@[expose] public noncomputable section
open MeasureTheory Bornology Filter Set Topology
open scoped Function
namespace Packing

namespace Lines
variable {d : ℕ} {U : Set (X d)} {e : X d}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- Reverse the orientation of a segment by exchanging its endpoints. -/
def exchange (e : X d) : (ℝ × X d) ≃ᵐ (ℝ × X d) where
  toFun p := (-p.1, p.2 + p.1 • e)
  invFun p := (-p.1, p.2 + p.1 • e)
  left_inv p := by simp
  right_inv p := by simp
  measurable_toFun := by
    change Measurable (fun p : ℝ × X d => (-p.1, p.2+p.1 • e))
    fun_prop
  measurable_invFun := by
    change Measurable (fun p : ℝ × X d => (-p.1, p.2+p.1 • e))
    fun_prop

theorem exchange_mp (e : X d) :
    MeasurePreserving (exchange e) (volume.prod volume) (volume.prod volume) := by
  exact MeasurePreserving.skew_product (g := fun t : ℝ => fun x : X d => x + t • e)
    (Measure.measurePreserving_neg volume) (by unfold Function.uncurry; fun_prop)
    (Eventually.of_forall fun t => map_add_right_eq_self volume (t • e))

def weighted (U : Set (X d)) (e : X d) (f : X d → E) (p : ℝ × X d) :=
  (fiber U e p.2).indicator (fun _ => (chordLength U e p.2)⁻¹ • f p.2) p.1

theorem chord_average (ho : IsOpen U) (hb : IsBounded U) (he : ‖e‖ = 1)
    {f : X d → E} (hf : Measurable f) (hi : IntegrableOn f U) :
    (∫ x in U, f x) =
      ∫ x in U, (chordLength U e x)⁻¹ • ∫ t in fiber U e x, f (x+t • e) := by
  let w := weighted U e f
  let μ : Measure (ℝ × X d) := volume.prod volume
  have hm : Measurable w := by
    have hh : MeasurableSet {p : ℝ × X d | p.1 ∈ fiber U e p.2} :=
      (fiber_graph ho hb he).preimage measurable_swap
    exact (((measurable_chordLength ho hb he).comp measurable_snd).inv.smul
      (hf.comp measurable_snd)).indicator hh
  have havg (x : X d) : (∫ t, w (t,x)) = U.indicator f x := by
    unfold w weighted
    simp only
    rw [integral_indicator (fiber_open ho e x).measurableSet, setIntegral_const]
    by_cases hx : x ∈ U
    · rw [indicator_of_mem hx]
      exact smul_inv_smul₀ (length_pos ho hb he hx).ne' _
    · simp [empty hx, hx]
  have hw : Integrable w μ := by
    refine (integrable_prod_iff' hm.aestronglyMeasurable).mpr ⟨?_,?_⟩
    · filter_upwards with x
      have hfinite : volume (fiber U e x) ≠ ⊤ := by
        rw [fiber_eq ho hb he, Real.volume_Ioo]
        exact ENNReal.ofReal_ne_top
      exact (integrable_indicator_iff (fiber_open ho e x).measurableSet).mpr
        (integrableOn_const (C := (chordLength U e x)⁻¹ • f x) hfinite)
    · refine ((integrable_indicator_iff ho.measurableSet).mpr hi).norm.congr ?_
      filter_upwards with x
      rw [← havg x]
      change ‖∫ t, (fiber U e x).indicator (fun _ => (chordLength U e x)⁻¹ • f x) t‖ =
        ∫ t, ‖(fiber U e x).indicator (fun _ => (chordLength U e x)⁻¹ • f x) t‖
      rw [integral_indicator (fiber_open ho e x).measurableSet]
      simp_rw [norm_indicator_eq_indicator_norm]
      rw [integral_indicator (fiber_open ho e x).measurableSet, setIntegral_const,
        setIntegral_const,norm_smul,Real.norm_of_nonneg measureReal_nonneg,smul_eq_mul]
  have hflip (x : X d) (t : ℝ) :
      w (exchange e (t,x)) = (fiber U e x).indicator
        (fun s => (chordLength U e x)⁻¹ • f (x+s • e)) t := by
    change (fiber U e (x+t • e)).indicator
      (fun _ => (chordLength U e (x+t • e))⁻¹ • f (x+t • e)) (-t) = _
    by_cases ht : t ∈ fiber U e x
    · rw [indicator_of_mem (reverse ht),indicator_of_mem ht,length_along ho hb he ht]
    · have hn : -t ∉ fiber U e (x+t • e) := fun h => ht (by simpa using reverse h)
      rw [indicator_of_notMem hn,indicator_of_notMem ht]
  calc
    _ = ∫ p, w p ∂μ := by
      rw [integral_prod_symm w hw, ← integral_indicator ho.measurableSet]
      simp_rw [havg]
    _ = ∫ p, w (exchange e p) ∂μ :=
      ((exchange_mp e).integral_comp (exchange e).measurableEmbedding w).symm
    _ = _ := by
      change (∫ z, (w ∘ exchange e) z ∂volume.prod volume) = _
      rw [integral_prod_symm _ ((exchange_mp e).integrable_comp_of_integrable hw),
        ← integral_indicator ho.measurableSet]
      apply integral_congr_ae
      filter_upwards with x
      change (∫ t, w (exchange e (t,x))) = _
      simp_rw [hflip]
      rw [integral_indicator (fiber_open ho e x).measurableSet, integral_smul]
      by_cases hx : x ∈ U
      · rw [indicator_of_mem hx]
      · simp [empty hx,hx]

end Lines
end Packing
