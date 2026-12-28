-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Split the closed variational count along two localized smooth test maps.
module
public import Packing.Core
public import Packing.Stability.DirectSum

@[expose] public noncomputable section
open MeasureTheory Set Metric Filter Topology
open scoped ContDiff ENNReal
namespace Packing.Exterior
open Stability
variable {d : ℕ} {F G H : Set (X d)} {U V T : X d → ℝ} {M B : ℝ}

def form (F : Set (X d)) (U : X d → ℝ) (E : ℝ) (u : X d → ℝ) :=
  HeatDomain.energy u - (∫ x in F, U x * u x ^ 2) - E * HeatDomain.mass u

@[simp] theorem form_zero (F : Set (X d)) (U : X d → ℝ) (E : ℝ) :
    form F U E 0 = 0 := by simp [form, HeatDomain.energy, HeatDomain.mass]

section
variable {W : Type} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]

private theorem strict_trial (hM : 0 ≤ M) (hU : Potential F U M) (E : ℝ)
    (L : W →ₗ[ℝ] (X d → ℝ)) (ht : ∀ x, L x ∈ HeatDomain.testFunctions F)
    (hq : ∀ x, x ≠ 0 → form F U E (L x) < 0) (hf : (counted F U E).Finite) :
    Module.finrank ℝ W ≤ (counted F U E).ncard := by
  have hi : Function.Injective L := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    by_contra hn
    have := hq x hn
    simp [hx] at this
  suffices Iio (Module.finrank ℝ W) ⊆ counted F U E by
    simpa using Set.ncard_le_ncard this hf
  intro k hk
  have hk' : k + 1 ≤ Module.finrank ℝ W := hk
  have hp : 0 < Module.finrank ℝ W := by omega
  obtain ⟨x,hx⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hp
  have hne : F.Nonempty := by
    by_contra h
    apply hx
    apply hi
    rw [map_zero]
    funext y
    exact image_eq_zero_of_notMem_tsupport (fun hy => h ⟨y, (ht x).2.2 hy⟩)
  obtain ⟨f,hf'⟩ := (finrank_le_iff_exists_linearMap (R := ℝ)
    (M := Fin (k+1) → ℝ) (M' := W)).mp (by simpa using hk')
  refine ⟨hne, csInf_le ⟨_, eigenvalue_lower_bound hM hU k⟩
    ⟨LinearMap.range (L.comp f), ?_, ?_, ?_⟩⟩
  · rintro _ ⟨y,rfl⟩
    exact ht _
  · rw [LinearMap.finrank_range_of_inj (f := L.comp f) (hi.comp hf')]
    simp
  · rintro _ ⟨y,rfl⟩
    apply sub_nonpos.mp
    change form F U E (L (f y)) ≤ 0
    by_cases hz : f y = 0
    · simp [hz]
    exact (hq _ hz).le

/-- Diagonalize only the first localized form. Its zero weights go on
the second side, where the strict margin still makes the form negative. -/
theorem split_dim (hB : 0 ≤ B) (hV : Potential G V B) (hT : Potential H T B)
    (E : ℝ) (hG : (counted G V E).Finite) (hH : (counted H T E).Finite)
    (L R : W →ₗ[ℝ] (X d → ℝ))
    (hl : ∀ x, L x ∈ HeatDomain.testFunctions G)
    (hr : ∀ x, R x ∈ HeatDomain.testFunctions H)
    (Q : QuadraticForm ℝ W) (hQ : ∀ x, Q x = form G V E (L x))
    (hs : ∀ x, x ≠ 0 → form G V E (L x) + form H T E (R x) < 0) :
    Module.finrank ℝ W ≤ (counted G V E).ncard + (counted H T E).ncard := by
  classical
  obtain ⟨w,⟨e⟩⟩ := QuadraticForm.equivalent_weightedSumSquares Q
  let s := {i | w i < 0}
  let j (a : Set (Fin (Module.finrank ℝ W))) :=
    e.symm.toLinearMap.comp (Pi.spanSubset ℝ a).subtype
  have hj (a) : Function.Injective (j a) := e.symm.injective.comp (Submodule.subtype_injective _)
  have hd (a) (x : Pi.spanSubset ℝ a) : form G V E (L (j a x)) =
      ∑ i, w i * (x.val i * x.val i) := by
    rw [← hQ]
    change Q (e.symm x.val) = _
    rw [e.symm.map_app, QuadraticMap.weightedSumSquares_apply]
    simp [smul_eq_mul]
  have h₁ := strict_trial hB hV E (L.comp (j s)) (fun _ => hl _) (by
    intro x hx
    rw [LinearMap.comp_apply, hd]
    apply Finset.sum_neg'
    · intro i _
      by_cases hi : i ∈ s
      · exact mul_nonpos_of_nonpos_of_nonneg (le_of_lt hi) (mul_self_nonneg _)
      · simp [Pi.mem_spanSubset_iff.mp x.property i hi]
    · obtain ⟨i,hi⟩ : ∃ i, x.val i ≠ 0 := by
        by_contra! h
        exact hx (Subtype.ext (funext h))
      have hmem : i ∈ s := by
        by_contra h
        exact hi (Pi.mem_spanSubset_iff.mp x.property i h)
      exact ⟨i, Finset.mem_univ _, mul_neg_of_neg_of_pos hmem (mul_self_pos.mpr hi)⟩) hG
  have h₂ := strict_trial hB hT E (R.comp (j sᶜ)) (fun _ => hr _) (by
    intro x hx
    have hh := hs (j sᶜ x) ((map_ne_zero_iff _ (hj _)).mpr hx)
    rw [hd] at hh
    have hn : 0 ≤ ∑ i, w i * (x.val i * x.val i) := by
      refine Finset.sum_nonneg fun i _ => ?_
      by_cases hi : i ∈ sᶜ
      · exact mul_nonneg (le_of_not_gt hi) (mul_self_nonneg _)
      · simp [Pi.mem_spanSubset_iff.mp x.property i hi]
    exact (le_add_of_nonneg_left hn).trans_lt hh) hH
  rw [Pi.dim_spanSubset] at h₁ h₂
  have hv := Nat.add_le_add h₁ h₂
  rw [Set.ncard_add_ncard_compl s] at hv
  simpa using hv

end

private theorem count_right (hd : 1 ≤ d) (ho : IsOpen F) (hb : Bornology.IsBounded F)
    (hM : 0 ≤ M) (hU : Potential F U M) :
    ∀ᶠ E : ℝ in 𝓝[>] 1, counted F U E ⊆ counted F U 1 := by
  have h : ∀ᶠ E : ℝ in 𝓝[>] 1, ∀ k ∈ counted F U 2,
      potentialEigenvalue F U k ≤ E → potentialEigenvalue F U k ≤ 1 := by
    refine (eventually_all_finite (counted_finite hd ho hb hM hU _)).mpr ?_
    intro k _
    rcases le_or_gt (potentialEigenvalue F U k) 1 with hk|hk
    · exact Eventually.of_forall fun _ _ => hk
    · filter_upwards [(gt_mem_nhds hk : Iio _ ∈ 𝓝 (1 : ℝ)) |> mem_nhdsWithin_of_mem_nhds] with E hE
      exact fun hle => ((show E < _ from hE).not_ge hle).elim
  filter_upwards [h, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (1:ℝ) < 2))] with E he hE
  exact fun k hk => ⟨hk.1, he k ⟨hk.1,hk.2.trans (show E < 2 from hE).le⟩ hk.2⟩

theorem split_count (hd : 1 ≤ d) (ho : IsOpen F) (hU : Potential F U M)
    (hg : IsOpen G) (hgb : Bornology.IsBounded G) (hh : IsOpen H) (hhb : Bornology.IsBounded H)
    (hB : 0 ≤ B) (hV : Potential G V B) (hT : Potential H T B)
    (L R : (X d → ℝ) →ₗ[ℝ] (X d → ℝ))
    (hl : ∀ u ∈ HeatDomain.testFunctions F, L u ∈ HeatDomain.testFunctions G)
    (hr : ∀ u ∈ HeatDomain.testFunctions F, R u ∈ HeatDomain.testFunctions H)
    (hq : ∀ E : ℝ, ∃ Q : QuadraticForm ℝ (HeatDomain.testFunctions G),
      ∀ u, Q u = form G V E u.val)
    (hs : ∀ E : ℝ, ∀ u ∈ HeatDomain.testFunctions F,
      form G V E (L u) + form H T E (R u) ≤ form F U E u) :
    potentialCount F 1 U ≤ potentialCount G 1 V + potentialCount H 1 T := by
  obtain ⟨E, h₁, h₂, hE⟩ := ((count_right hd hg hgb hB hV).and
    ((count_right hd hh hhb hB hT).and self_mem_nhdsWithin)).exists
  change 1 < E at hE
  obtain ⟨Q,hQ⟩ := hq E
  have hG := counted_finite hd hg hgb hB hV
  have hH := counted_finite hd hh hhb hB hT
  rw [← counted_ncard, ← counted_ncard, ← counted_ncard, ← Nat.cast_add, Nat.cast_le]
  suffices counted F U 1 ⊆ Iio ((counted G V 1).ncard + (counted H T 1).ncard) by
    simpa using Set.ncard_le_ncard this (finite_Iio _)
  intro k hk
  obtain ⟨W, hW, hw, hrank, he⟩ := counted_trials hd ho hU hk ((E-1)/2) (by linarith)
  let l := (L.comp W.subtype).codRestrict (HeatDomain.testFunctions G) (fun x => hl _ (hw x.property))
  have hdim := split_dim hB hV hT E (hG E) (hH E) (L.comp W.subtype) (R.comp W.subtype)
    (fun x => hl _ (hw x.property)) (fun x => hr _ (hw x.property)) (Q.comp l)
    (fun x => hQ (l x)) (by
      intro x hx
      apply (hs E x.val (hw x.property)).trans_lt
      have hp := HeatDomain.mass_pos (hw x.property) (show x.val ≠ 0 from fun h => hx (Subtype.ext h))
      unfold form
      exact sub_neg.mpr ((he _ x.property).trans_lt (mul_lt_mul_of_pos_right (by linarith) hp)))
  rw [hrank] at hdim
  exact hdim.trans (Nat.add_le_add (Set.ncard_le_ncard h₁ (hG 1)) (Set.ncard_le_ncard h₂ (hH 1)))

end Packing.Exterior
