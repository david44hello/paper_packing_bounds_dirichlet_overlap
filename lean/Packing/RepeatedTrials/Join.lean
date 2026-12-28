-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Repeated Fourier trials for the cube estimate in section 3.
module
public import Packing.Core
public import Packing.Stability.DirectSum
public import Packing.Recovery

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ComplexConjugate InnerProductSpace
namespace Packing.RepeatedTrials
open Classical Stability
variable {d n k r : ℕ} {R b A δ M : ℝ}

open HeatDomain (testFunctions)
open scoped Function

variable {F G S : Set (X d)} {U : X d → ℝ} {E : ℝ}

theorem potential_integrable (hU : Potential F U M) (hb : Bornology.IsBounded F) :
    IntegrableOn U F := by
  let _ : IsFiniteMeasure (volume.restrict F) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hb.measure_lt_top⟩
  refine (integrable_const M).mono' hU.1 ?_
  filter_upwards [hU.2] with x hx
  rw [Real.norm_eq_abs,abs_of_nonneg hx.1]
  exact hx.2

theorem count_space (hd : 1 ≤ d) (ho : IsOpen F) (hb : Bornology.IsBounded F)
    (hM : 0 < M) (hU : Potential F U M) :
    ∃ k, Trials F U 1 k ∧ potentialCount F 1 U ≤ k := by
  rw [← counted_ncard]
  have hh := counted_finite hd ho hb hM.le hU 1
  rcases (counted F U 1).eq_empty_or_nonempty with he|hne
  · exact ⟨0, Trials.zero, by simp [he]⟩
  obtain ⟨j,hj,hmax⟩ := hh.exists_maximalFor id _ hne
  refine ⟨j+1,counted_trials hd ho hU hj,Nat.cast_le.mpr ?_⟩
  have hsub : counted F U 1 ⊆ Iic j := by
    intro k hk
    exact le_of_not_gt fun h' => h'.not_ge (hmax hk h'.le)
  simpa using Set.ncard_le_ncard hsub (finite_Iic j)

theorem move_trials (h : Trials F U E k) (ho : IsOpen F) (φ : X d ≃ᵢ X d) :
    Trials (φ '' F) (U ∘ φ.symm) E k := by
  intro ε he
  obtain ⟨V,hV,hv,hdim,hcost⟩ := h ε he
  have ht : V.map (Motion.push φ).toLinearMap ≤ testFunctions (φ '' F) := by
    rintro _ ⟨u,hu,rfl⟩
    exact Motion.preserved φ (hv hu)
  refine ⟨V.map (Motion.push φ).toLinearMap, inferInstance,ht,
    ((Motion.push φ).finrank_map_eq V).trans hdim,?_⟩
  rintro _ ⟨u,hu,rfl⟩
  have hh : φ '' F = φ.symm ⁻¹' F := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      simpa using hy
    · intro hx
      exact ⟨φ.symm x,hx,φ.apply_symm_apply x⟩
  have hm := (motion_preserves φ.symm).restrict_preimage ho.measurableSet
  change HeatDomain.energy (Motion.push φ u) - (∫ x in φ '' F,
    U (φ.symm x) * (u (φ.symm x))^2) ≤ _ * HeatDomain.mass (Motion.push φ u)
  rw [Motion.energy _ (hv hu).1,Motion.mass,hh]
  have hi := hm.integral_comp φ.symm.toHomeomorph.measurableEmbedding (fun x => U x * u x ^ 2)
  exact (congrArg (fun r => HeatDomain.energy u - r) hi).le.trans (hcost u hu)

private theorem zero_out {u : X d → ℝ} (hu : u ∈ testFunctions F) {x : X d} (hx : x ∉ F) :
    u x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hu.2.2 h))

theorem test_integrable (hU : IntegrableOn U F)
    {u : X d → ℝ} (hu : u ∈ testFunctions F) : IntegrableOn (fun x => U x * u x^2) F := by
  obtain ⟨C,hC⟩ := hu.2.1.exists_bound_of_continuous hu.1.continuous
  exact (show Integrable U (volume.restrict F) from hU).mul_bdd
    (g := fun x => u x ^ 2) (hu.1.continuous.pow 2).aestronglyMeasurable (c := C^2)
    (Eventually.of_forall fun x => by rw [norm_pow];exact pow_le_pow_left₀ (norm_nonneg _) (hC x) 2)

theorem add_trials (hf : IsOpen F) (hg : IsOpen G) (h : Disjoint F G)
    (hi : IntegrableOn U F) (hj : IntegrableOn U G)
    (ht : Trials F U E n) (ht' : Trials G U E k) :
    Trials (F ∪ G) U E (n+k) := by
  intro ε hε
  obtain ⟨V, hV, hv, hd, he⟩ := ht ε hε
  obtain ⟨W, hW, hw, hd', he'⟩ := ht' ε hε
  have hdis : Disjoint V W := by
    apply disjoint_iff.mpr
    rw [Submodule.eq_bot_iff]
    intro u hu
    ext x
    by_cases hx : x ∈ F
    · exact zero_out (hw hu.2) (disjoint_left.mp h hx)
    · exact zero_out (hv hu.1) hx
  refine ⟨V ⊔ W, inferInstance, sup_le ?_ ?_, ?_, ?_⟩
  · intro u hu
    exact HeatDomain.testFunctions_mono subset_union_left (hv hu)
  · intro u hu
    exact HeatDomain.testFunctions_mono subset_union_right (hw hu)
  · have hdim := Submodule.finrank_sup_add_finrank_inf_eq V W
    rw [disjoint_iff.mp hdis, hd, hd'] at hdim
    simpa using hdim
  · intro f hf'
    obtain ⟨u,hu,v,hv',rfl⟩ := Submodule.mem_sup.mp hf'
    have hu' := hv hu
    have hv'' := hw hv'
    have heq : (∫ x in F ∪ G, U x * (u+v) x ^ 2) =
        (∫ x in F, U x * u x ^ 2) + ∫ x in G, U x * v x ^ 2 := by
      have hf' : EqOn (fun x => U x * (u+v) x ^ 2) (fun x => U x * u x ^ 2) F :=
        fun x hx => by simp [zero_out hv'' (disjoint_left.mp h hx)]
      have hg' : EqOn (fun x => U x * (u+v) x ^ 2) (fun x => U x * v x ^ 2) G :=
        fun x hx => by simp [zero_out hu' (disjoint_left.mp h.symm hx)]
      rw [setIntegral_union h hg.measurableSet
        ((test_integrable hi hu').congr_fun hf'.symm hf.measurableSet)
        ((test_integrable hj hv'').congr_fun hg'.symm hg.measurableSet),
        setIntegral_congr_fun hf.measurableSet hf',setIntegral_congr_fun hg.measurableSet hg']
    rw [energy_add h hu' hv'', mass_add h hu' hv'', heq, mul_add]
    linarith only [he u hu,he' v hv']

end Packing.RepeatedTrials
