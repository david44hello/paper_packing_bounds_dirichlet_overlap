-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Section 3. Direct sums for the closed perturbed count.
module
public import Packing.Stability.Counts

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal Asymptotics
namespace Packing.Stability
open Classical
variable {d : ℕ} {F S : Set (X d)} {M : ℝ} {U : X d → ℝ}

variable {G : Set (X d)} {u v : X d → ℝ} {E : ℝ} {n k : ℕ}

private theorem test_zero (hu : u ∈ HeatDomain.testFunctions F) {x : X d} (hx : x ∉ F) :
    u x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hu.2.2 h))

private theorem grad_integrable (hu : u ∈ HeatDomain.testFunctions F) :
    Integrable (fun x => ∑ i : Fin d, (fderiv ℝ u x (EuclideanSpace.single i 1)) ^ 2) := by
  refine integrable_finsetSum _ fun i _ => ?_
  have hc : Continuous (fun x => (fderiv ℝ u x (EuclideanSpace.single i 1)) ^ 2) :=
    ((hu.1.continuous_fderiv (by simp)).clm_apply continuous_const).pow 2
  exact hc.integrable_of_hasCompactSupport
    ((hu.2.1.fderiv_apply ℝ (EuclideanSpace.single i 1)).comp_left (g := fun z : ℝ => z^2)
      (by norm_num))

theorem energy_add (h : Disjoint F G) (hu : u ∈ HeatDomain.testFunctions F)
    (hv : v ∈ HeatDomain.testFunctions G) :
    HeatDomain.energy (u+v) = HeatDomain.energy u + HeatDomain.energy v := by
  unfold HeatDomain.energy
  rw [← integral_add (grad_integrable hu) (grad_integrable hv)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [fderiv_add (hu.1.differentiable (by simp) x) (hv.1.differentiable (by simp) x)]
  by_cases hx : x ∈ F
  · have hz : x ∉ tsupport v := fun hx' => disjoint_left.mp h hx (hv.2.2 hx')
    simp [fderiv_of_notMem_tsupport ℝ hz]
  · have hz : x ∉ tsupport u := fun hx' => hx (hu.2.2 hx')
    simp [fderiv_of_notMem_tsupport ℝ hz]

private theorem mass_integrable (hu : u ∈ HeatDomain.testFunctions F) :
    Integrable (fun x => u x ^ 2) :=
  (show Continuous (fun x => u x ^ 2) from hu.1.continuous.pow 2).integrable_of_hasCompactSupport
    (hu.2.1.comp_left (g := fun z : ℝ => z ^ 2) (by norm_num))

theorem mass_add (h : Disjoint F G) (hu : u ∈ HeatDomain.testFunctions F)
    (hv : v ∈ HeatDomain.testFunctions G) :
    HeatDomain.mass (u+v) = HeatDomain.mass u + HeatDomain.mass v := by
  unfold HeatDomain.mass
  rw [← integral_add (mass_integrable hu) (mass_integrable hv)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ F
  · simp [test_zero hv (disjoint_left.mp h hx)]
  · simp [test_zero hu hx]

private theorem cost_union (hf : IsOpen F) (hg : IsOpen G) (h : Disjoint F G)
    (hz : ∀ x ∈ G, U x = 0) (hv : v ∈ HeatDomain.testFunctions G) :
    (∫ x in F ∪ G, U x * (u+v) x ^ 2) = ∫ x in F, U x * u x ^ 2 := by
  refine Eq.trans (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
    (hf.union hg).measurableSet subset_union_left ?_) ?_
  · intro x hx
    simp [hz x (hx.1.resolve_left hx.2)]
  · exact setIntegral_congr_fun hf.measurableSet fun x hx => by
      simp [test_zero hv (disjoint_left.mp h hx)]

def Trials (F : Set (X d)) (U : X d → ℝ) (E : ℝ) (n : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ W : Submodule ℝ (X d → ℝ), Module.Finite ℝ W ∧
    W ≤ HeatDomain.testFunctions F ∧ Module.finrank ℝ W = n ∧
    ∀ u ∈ W, HeatDomain.energy u - (∫ x in F, U x * u x ^ 2) ≤ (E+ε) * HeatDomain.mass u

theorem Trials.zero : Trials F U E 0 := by
  intro ε _
  refine ⟨⊥, inferInstance, bot_le, by simp, ?_⟩
  intro u hu
  rw [Submodule.mem_bot] at hu
  simp [hu, HeatDomain.energy, HeatDomain.mass]

theorem Trials.add (hf : IsOpen F) (hg : IsOpen G) (h : Disjoint F G)
    (hz : ∀ x ∈ G, U x = 0) (ht : Trials F U E n) (ht' : Trials G 0 E k) :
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
    · exact test_zero (hw hu.2) (disjoint_left.mp h hx)
    · exact test_zero (hv hu.1) hx
  refine ⟨V ⊔ W, inferInstance, sup_le ?_ ?_, ?_, ?_⟩
  · intro u hu
    exact ⟨(hv hu).1, (hv hu).2.1, (hv hu).2.2.trans subset_union_left⟩
  · intro u hu
    exact ⟨(hw hu).1, (hw hu).2.1, (hw hu).2.2.trans subset_union_right⟩
  · have hdim := Submodule.finrank_sup_add_finrank_inf_eq V W
    rw [disjoint_iff.mp hdis, hd, hd'] at hdim
    simpa using hdim
  · intro f hf'
    obtain ⟨u,hu,v,hv',rfl⟩ := Submodule.mem_sup.mp hf'
    rw [energy_add h (hv hu) (hw hv'), mass_add h (hv hu) (hw hv'),
      cost_union hf hg h hz (hw hv'), mul_add]
    have hh := he' v hv'
    simp only [Pi.zero_apply, zero_mul, integral_zero, sub_zero] at hh
    linarith [he u hu]

def counted (F : Set (X d)) (U : X d → ℝ) (E : ℝ) : Set ℕ :=
  {k | F.Nonempty ∧ potentialEigenvalue F U k ≤ E}

theorem counted_ncard (F : Set (X d)) (U : X d → ℝ) (E : ℝ) :
    (counted F U E).ncard = potentialCount F E U := by
  rcases F.eq_empty_or_nonempty with h|h
  · simp [h, counted, potentialCount]
  · simp [counted, potentialCount, h.ne_empty, h]

theorem counted_finite (hd : 1 ≤ d) (ho : IsOpen F) (hb : Bornology.IsBounded F)
    (hM : 0 ≤ M) (hU : Potential F U M) (E : ℝ) : (counted F U E).Finite := by
  rcases F.eq_empty_or_nonempty with h|hn
  · simp [h, counted]
  refine (finite_closed hd ho hb hn (E+M)).subset ?_
  intro k hk
  exact sub_le_iff_le_add.mp ((potentialEigenvalue_comparison hd ho hn hM hU k).trans hk.2)

theorem counted_trials (hd : 1 ≤ d) (ho : IsOpen F) (hU : Potential F U M)
    (hk : k ∈ counted F U E) : Trials F U E (k+1) := by
  intro ε hε
  obtain ⟨a,⟨W,hw,hr,ha⟩,hε'⟩ :=
    exists_lt_of_csInf_lt (upperBounds_nonempty hd ho hk.1 hU k) (hk.2.trans_lt
      (lt_add_of_pos_right E hε))
  refine ⟨W, Module.finite_of_finrank_eq_succ hr, hw, hr, fun u hu => (ha u hu).trans ?_⟩
  exact mul_le_mul_of_nonneg_right hε'.le (integral_nonneg fun _ => sq_nonneg _)

theorem Trials.mem (hM : 0 ≤ M) (hU : Potential F U M) (hne : F.Nonempty)
    (ht : Trials F U E (k+1)) : k ∈ counted F U E := by
  refine ⟨hne, le_of_forall_pos_le_add fun ε hε => ?_⟩
  obtain ⟨W,_,hw,hr,ha⟩ := ht ε hε
  exact csInf_le ⟨_, eigenvalue_lower_bound hM hU k⟩ ⟨W,hw,hr,ha⟩


/-- Move the free indices past the largest perturbed index. This handles ties
without needing the infimum to be attained by smooth tests. -/
theorem direct_sum_le (hd : 1 ≤ d) (hf : IsOpen F) (hg : IsOpen G)
    (hb : Bornology.IsBounded (F ∪ G)) (h : Disjoint F G)
    (hM : 0 ≤ M) (hU : Potential (F ∪ G) U M) (hz : ∀ x ∈ G, U x = 0) (E : ℝ) :
    potentialCount F E U + N G E ≤ potentialCount (F ∪ G) E U := by
  have huf : Potential F U M := by
    have hm := Measure.restrict_mono (μ := (volume : Measure (X d)))
      (ν := volume) subset_union_left (le_refl volume) (s := F) (s' := F ∪ G)
    exact ⟨hU.1.mono_measure hm, ae_mono hm hU.2⟩
  have ha := counted_finite hd hf (hb.subset subset_union_left) hM huf E
  have zeroU := Potential.zero G hM
  have hb' := counted_finite hd hg (hb.subset subset_union_right) hM zeroU E
  have hc := counted_finite hd (hf.union hg) hb hM hU E
  obtain ⟨m,hm,hlt⟩ : ∃ m, Trials F U E m ∧ ∀ k ∈ counted F U E, k < m := by
    rcases (counted F U E).eq_empty_or_nonempty with he|hne
    · exact ⟨0, Trials.zero, by simp [he]⟩
    obtain ⟨j,hj,hmax⟩ := ha.exists_maximalFor id _ hne
    refine ⟨j+1, counted_trials hd hf huf hj, ?_⟩
    intro k hk
    exact Nat.lt_succ_of_le (le_of_not_gt fun h' => h'.not_ge (hmax hk h'.le))
  have hdj : Disjoint (counted F U E) ((fun j => m+j) '' (counted G 0 E)) := by
    rw [disjoint_left]
    rintro _ hk ⟨j,_,rfl⟩
    exact (hlt _ hk).not_ge (Nat.le_add_right _ _)
  have hsub : counted F U E ∪ ((fun j => m+j) '' (counted G 0 E)) ⊆
      counted (F ∪ G) U E := by
    rintro k (hk|⟨j,hj,rfl⟩)
    · apply Trials.mem hM hU (hk.1.mono subset_union_left)
      simpa using (counted_trials hd hf huf hk).add hf hg h hz Trials.zero
    · apply Trials.mem hM hU (hj.1.mono subset_union_right)
      simpa only [add_assoc] using hm.add hf hg h hz (counted_trials hd hg zeroU hj)
  have hcard := Set.ncard_le_ncard hsub hc
  rw [ncard_union_eq hdj ha (hb'.image _), ncard_image_of_injective _
    (show Function.Injective (fun j => m+j) from fun _ _ h' => Nat.add_left_cancel h')] at hcard
  rw [← potentialCount_zero G, ← counted_ncard, ← counted_ncard, ← counted_ncard]
  exact_mod_cast hcard

end Packing.Stability
