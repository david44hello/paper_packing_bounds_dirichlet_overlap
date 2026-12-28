-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Repeated Fourier trials for the cube estimate in section 3.
module
public import Packing.Core
public import Packing.Stability.Torus
public import Packing.RepeatedTrials.Join
public import Packing.RepeatedTrials.Tiling

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ComplexConjugate InnerProductSpace
namespace Packing.RepeatedTrials
open Classical Stability
variable {d n k r : ℕ} {R b A δ M : ℝ}

open scoped Function
variable {F G S : Set (X d)} {U : X d → ℝ}

theorem union_trials {P : Fin n → Set (X d)} (hop : ∀ i, IsOpen (P i))
    (hp : Pairwise (Disjoint on P)) (hs : ∀ i, P i ⊆ cube d R)
    (hi : IntegrableOn U (cube d R)) (ht : ∀ i, Trials (P i) U 1 k) :
    Trials (⋃ i, P i) U 1 (n*k) := by
  have h (s : Finset (Fin n)) : Trials (⋃ i ∈ s, P i) U 1 (s.card * k) := by
    induction s using Finset.induction_on with
    | empty => simpa using (Trials.zero (F := (∅ : Set (X d))) (U := U) (E := 1))
    | @insert a s ha ih =>
      have hdis : Disjoint (P a) (⋃ i ∈ s, P i) := by
        simp only [Set.disjoint_iUnion_right]
        intro i hi
        exact hp (by rintro rfl; exact ha hi)
      have hos := isOpen_iUnion fun i => isOpen_iUnion fun _ : i ∈ s => hop i
      rw [Finset.card_insert_of_notMem ha, Nat.succ_mul, Nat.add_comm, Finset.set_biUnion_insert]
      exact add_trials (hop a) hos hdis (hi.mono_set (hs a))
        (hi.mono_set (iUnion₂_subset fun i _ => hs i)) (ht a) ih
  simpa using h Finset.univ

namespace Tiles
variable (T : Tiles F S R n)

def copyPot (U : X d → ℝ) (i : Fin n) :=
  (T.part i).indicator (U ∘ (T.move i).symm)

def W (U : X d → ℝ) (x : X d) := ∑ i, T.copyPot U i x

theorem on_part (U : X d → ℝ) (i : Fin n) {x : X d} (hx : x ∈ T.part i) :
    T.W U x = U ((T.move i).symm x) := by
  unfold W
  rw [Finset.sum_eq_single i]
  · simp [copyPot,hx]
  · intro j _ hj
    exact indicator_of_notMem (show x ∉ T.part j from disjoint_left.mp (T.disjoint hj.symm) hx) _
  · simp

theorem transported (hF : IsOpen F) (hU : Potential F U M) (i : Fin n) :
    Potential (T.part i) (U ∘ (T.move i).symm) M ∧
      (∫ x in T.part i, U ((T.move i).symm x)) = ∫ x in F, U x := by
  have heq : T.part i = (T.move i).symm ⁻¹' F := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      simpa using hy
    · intro hx
      exact ⟨(T.move i).symm x,hx,(T.move i).apply_symm_apply x⟩
  rw [heq]
  have h := (motion_preserves (T.move i).symm).restrict_preimage hF.measurableSet
  exact ⟨⟨hU.1.comp_measurePreserving h,h.quasiMeasurePreserving.ae hU.2⟩,
    h.integral_comp (T.move i).symm.toHomeomorph.measurableEmbedding U⟩

theorem repeated_potential (_hR : 0 < R) (hfs : Enclosed F S)
    (hM : 0 < M) (hU : Potential F U M) :
    Potential (cube d R) (T.W U) M ∧ average R (T.W U) = (∫ x in F, U x) / vol S := by
  have ho (i) : MeasurableSet (T.part i) :=
    ((T.move i).toHomeomorph.isOpenMap _ hfs.inner).measurableSet
  have ht := T.transported hfs.inner hU
  have hi (i) : Integrable (T.copyPot U i) :=
    (integrable_indicator_iff (ho i)).mpr (potential_integrable (ht i).1
      ((cube_bounded _ _).subset (T.inside i)))
  have hint : Integrable (T.W U) := integrable_finsetSum _ fun i _ => hi i
  refine ⟨⟨hint.aestronglyMeasurable.restrict, ae_restrict_of_ae ?_⟩,?_⟩
  · have he : ∀ᵐ x, ∀ i, x ∈ T.part i → U ((T.move i).symm x) ∈ Icc 0 M :=
      ae_all_iff.mpr fun i => (ae_restrict_iff' (ho i)).mp (ht i).1.2
    filter_upwards [he] with x hx
    by_cases h : ∃ i, x ∈ T.part i
    · obtain ⟨i,hi⟩ := h
      rw [T.on_part U i hi]
      exact hx i hi
    · push Not at h
      simp [W,copyPot,h,hM.le]
  · have he : ∀ x ∉ cube d R, T.W U x = 0 := by
      intro x hx
      exact Finset.sum_eq_zero fun i _ => indicator_of_notMem
        (show x ∉ T.part i from fun h => hx (T.inside i h)) _
    have h1 (i) : (∫ x, T.copyPot U i x) = ∫ x in F, U x := by
      rw [copyPot,integral_indicator (ho i)]
      exact (ht i).2
    rw [Stability.average,setIntegral_eq_integral_of_forall_compl_eq_zero he]
    unfold W
    rw [integral_finsetSum _ (fun i _ => hi i)]
    simp only [h1,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,T.vol_eq]
    exact mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr T.nonempty.ne')

theorem repeated_trials (hR : 0 < R) (hfs : Enclosed F S) (hM : 0 < M)
    (hU : Potential F U M) (h : Trials F U 1 k) : Trials T.domain (T.W U) 1 (n*k) := by
  have hi := potential_integrable (T.repeated_potential hR hfs hM hU).1 (cube_bounded d R)
  have hop (i) : IsOpen (T.part i) := (T.move i).toHomeomorph.isOpenMap _ hfs.inner
  refine union_trials hop T.disjoint T.inside hi (fun i ε he => ?_)
  obtain ⟨V,hV,hv,hd,hc⟩ := move_trials h hfs.inner (T.move i) ε he
  refine ⟨V,hV,hv,hd,fun u hu => ?_⟩
  rw [setIntegral_congr_fun (g := fun x => (U ∘ (T.move i).symm) x * u x^2)
    (hop i).measurableSet (fun x hx => by rw [T.on_part U i hx];rfl)]
  exact hc u hu

end Tiles

end Packing.RepeatedTrials
