-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Shift the energy in the real test space and sum trials over all copies.
module
public import Packing.Core
public import Packing.LowerTrials.Potential
public import Packing.Stability.DirectSum
public import Packing.Rigid
public import Packing.RepeatedTrials.Copies

@[expose] public noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace Packing.LowerTrials
open Filler
variable {d n K J a : ℕ} {R t γ b A C : ℝ} {Z : Cell d}

open Stability HeatDomain
variable {U V : Set (X d)} {W : Density d A} {E : ℝ}

theorem vanishes {u : X d → ℝ} (hu : u ∈ testFunctions U) {x} (hx : x ∉ U) :
    u x = 0 := image_eq_zero_of_notMem_tsupport fun h => hx (hu.2.2 h)

theorem val_int {u : X d → ℝ} (hu : u ∈ testFunctions U) :
    Integrable (fun x => W.val x * u x ^ 2) := by
  have ht : Integrable (fun x => u x ^ 2) :=
    (show Continuous (fun x => u x ^ 2) from hu.1.continuous.pow 2).integrable_of_hasCompactSupport
      (hu.2.1.comp_left (g := fun x : ℝ => x ^ 2) (by norm_num))
  apply (ht.const_mul A).mono'
  · exact W.meas.aestronglyMeasurable.mul (hu.1.continuous.pow 2).aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_of_nonneg (mul_nonneg (W.nonneg _) (sq_nonneg _))]
  exact mul_le_mul_of_nonneg_right (W.bound _) (sq_nonneg _)

/-- Shift the energy origin only to use the common real basis routine. -/
theorem shift_identity (W : Density d A) (u : testFunctions U) (E : ℝ) :
    (∫ x in U, (W.val x + (E - 1)) * u.val x ^ 2) =
      (∫ x, W.val x * u.val x ^ 2) + (E-1) * mass u.val := by
  have hi : Integrable (fun x => u.val x ^ 2) :=
    (u.property.1.continuous.memLp_of_hasCompactSupport (p := 2) u.property.2.1).integrable_sq
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · simp_rw [add_mul]
    rw [integral_add (val_int u.property) (hi.const_mul _),integral_const_mul]
    rfl
  intro x hx
  simp [vanishes u.property hx]

theorem smaller {v : X d → ℝ} {k : ℕ} (h : Stability.Trials U v E k) (hn : n ≤ k) :
    Stability.Trials U v E n := by
  intro ε hε
  obtain ⟨S,hS,hs,hr,hq⟩ := h ε hε
  have hd := hn.trans_eq hr.symm
  obtain ⟨b,hb⟩ := exists_linearIndependent_of_le_finrank hd
  let B := S.subtype ∘ b
  have hi : LinearIndependent ℝ B := hb.map' S.subtype (Submodule.ker_subtype S)
  have hh : Submodule.span ℝ (range B) ≤ S := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i,rfl⟩
    exact (b i).property
  refine ⟨Submodule.span ℝ (range B), Submodule.finiteDimensional_of_le hh,hh.trans hs,?_,?_⟩
  · rw [finrank_span_eq_card hi,Fintype.card_fin]
  exact fun u hu => hq u (hh hu)

def smooth (U : Set (X d)) (W : Density d A) (E : ℝ) (n : ℕ) :=
  Stability.Trials U (fun x => W.val x + (E-1)) 1 n

theorem counted_smooth (hd : 1 ≤ d) (ho : IsOpen U) (hb : Bornology.IsBounded U)
    {v : X d → ℝ} (hA : 0 ≤ A) (hv : Potential U v A) (E : ℝ) (W : Density d A)
    (φ : X d ≃ᵢ X d) (he : ∀ᵐ x ∂volume.restrict U, W.val (φ x) = v x) :
    smooth (φ '' U) W E (counted U v E).ncard := by
  rcases (counted U v E).eq_empty_or_nonempty with hem|hne
  · rw [hem,ncard_empty]
    exact Trials.zero
  have ha := counted_finite hd ho hb hA hv E
  obtain ⟨j,hj,hmax⟩ := ha.exists_maximalFor id _ hne
  have hdim : (counted U v E).ncard ≤ j+1 := by
    have hh : counted U v E ⊆ Set.Iic j :=
      fun k hk => le_of_not_gt fun h => h.not_ge (hmax hk h.le)
    simpa using Set.ncard_le_ncard hh
  have htrial := RepeatedTrials.move_trials (smaller (counted_trials hd ho hv hj) hdim) ho φ
  intro ε hε
  obtain ⟨S,hS,hs,hr,hq⟩ := htrial ε hε
  refine ⟨S,hS,hs,hr,fun u hu => ?_⟩
  let w : testFunctions (φ '' U) := ⟨u,hs hu⟩
  have he' : (∫ x, W.val x * u x^2) = ∫ x in φ '' U, (v ∘ φ.symm) x * u x ^ 2 := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := φ '' U)
      (f := fun x => W.val x * u x ^ 2) (fun x hx => by simp [vanishes (hs hu) hx])]
    have hm : φ '' U = φ.symm ⁻¹' U := by
      ext x
      obtain ⟨y,rfl⟩ := φ.surjective x
      simp [φ.injective.mem_set_image]
    rw [hm]
    refine integral_congr_ae ?_
    have hp := (motion_preserves φ.symm).restrict_preimage ho.measurableSet
    filter_upwards [hp.quasiMeasurePreserving.ae he] with x hx
    simpa only [Function.comp_def, IsometryEquiv.apply_symm_apply] using congrArg (fun z => z * u x^2) hx
  have hx : (∫ x in φ '' U, (W.val x + (E-1)) * u x ^ 2) =
      (∫ x, W.val x * u x ^ 2) + (E-1) * mass u := shift_identity W w E
  rw [hx,he']
  linarith only [hq u hu]

theorem smooth_copies (P : Places Z R n) (hU : U ⊆ Z.Q) (ho : IsOpen U)
    (h : ∀ i, smooth (P.move i '' U) W E J) :
    smooth (P.set U) W E (n*J) := by
  have hi : IntegrableOn (fun x => W.val x + (E-1)) (cube d R) :=
    W.int.integrableOn.add (integrableOn_const (cube_bounded d R).measure_lt_top.ne)
  exact RepeatedTrials.union_trials (P := fun i => P.move i '' U)
    (fun i => (P.move i).toHomeomorph.isOpenMap _ ho)
    (fun i j hij => (P.disjoint hij).mono (image_mono hU) (image_mono hU))
    (fun i => (image_mono hU).trans (P.inside i)) hi h

end Packing.LowerTrials
