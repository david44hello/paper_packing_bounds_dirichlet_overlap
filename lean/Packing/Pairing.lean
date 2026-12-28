-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Packing.SumField
public import Packing.Directional

@[expose] public noncomputable section
open MeasureTheory Bornology Filter Set Topology
open scoped Function
namespace Packing

open scoped ContDiff
namespace Lines
variable {d m : ℕ} {P : Fin m → Set (X d)} {e : Fin m → X d}
variable {F : Set (X d)} {g : Fin m → X d → ℝ}

theorem vec_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (hp : pieces F P e) (hg : ∀ i, Controlled (P i) (g i))
    {v : X d → E} (hv : ContDiff ℝ 1 v) :
    (∫ x, fderiv ℝ v x (vec P e g x)) = ∑ i, ∫ x in P i, g i x • fderiv ℝ v x (e i) := by
  let W (i : Fin m) := (P i).indicator (fun x => g i x • fderiv ℝ v x (e i))
  have hw (i : Fin m) : Integrable (W i) :=
    (integrable_indicator_iff (hp.1 i).1.measurableSet).mpr
      ((hg i).smul (hp.1 i).1 (hp.1 i).2.1
        ((hv.continuous_fderiv (by simp)).clm_apply continuous_const))
  have h (x : X d) : fderiv ℝ v x (vec P e g x) = ∑ i, W i x := by
    rw [vec,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hx : x ∈ P i <;> simp [W,hx]
  simp_rw [h]
  rw [integral_finsetSum _ (fun i _ => hw i)]
  exact Finset.sum_congr rfl fun i _ => integral_indicator (hp.1 i).1.measurableSet

theorem scal_integral (hp : pieces F P e) (hg : ∀ i, Controlled (P i) (g i))
    {v : X d → ℂ} (hv : Continuous v) :
    (∫ x, scal P g x • v x) = ∑ i, ∫ x in P i, g i x • v x := by
  let W (i : Fin m) := (P i).indicator (fun x => g i x • v x)
  have hw (i : Fin m) : Integrable (W i) :=
    (integrable_indicator_iff (hp.1 i).1.measurableSet).mpr
      ((hg i).smul (hp.1 i).1 (hp.1 i).2.1 hv)
  have h (x : X d) : scal P g x • v x = ∑ i, W i x := by
    rw [scal,Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hx : x ∈ P i <;> simp [W,hx]
  simp_rw [h]
  rw [integral_finsetSum _ (fun i _ => hw i)]
  exact Finset.sum_congr rfl fun i _ => integral_indicator (hp.1 i).1.measurableSet

theorem unit (hp : pieces F P e) (u : HeatDomain.testFunctions F) :
    (∫ x, fderiv ℝ u.val x (vec P e (fun i => full (P i) (e i)) x)) = -(∫ x, u.val x) := by
  have hfull (i) := full_control (hp.1 i).1 (hp.1 i).2.1 (hp.1 i).2.2
  have hU : u.val ∈ HeatDomain.testFunctions (⋃ i, P i) := hp.2.2 ▸ u.property
  have ho (i) := (hp.1 i).1
  have hs := integral_eq_sum_integral_indicator ho hp.2.1 hU
  rw [vec_integral hp hfull (u.property.1.of_le (by simp)), hs, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hu := indicator_mem_testFunctions ho hp.2.1 hU i
  have hi := full_pair (ho i) (hp.1 i).2.1 (hp.1 i).2.2 hu
  rw [fderiv_indicator_test ho hp.2.1 hU i, setIntegral_indicator (ho i).measurableSet,
    inter_self] at hi
  rw [integral_indicator (ho i).measurableSet,← hi]
  exact setIntegral_congr_fun (ho i).measurableSet fun x hx =>
    by simp only [indicator_of_mem hx]

theorem split_field (hp : pieces F P e) :
    Decomposition (vec P e (fun i => full (P i) (e i))) (chords P e) := by
  have hfull (i) := full_control (hp.1 i).1 (hp.1 i).2.1 (hp.1 i).2.2
  have hall := vec_Lp hp hfull
  refine ⟨hall.1,hall.2,?_⟩
  intro s hs
  have ht (i) := cut_control (hp.1 i).1 (hp.1 i).2.1 (hp.1 i).2.2 hs
  have hg (i) := slope_control (hp.1 i).1 (hp.1 i).2.1 (hp.1 i).2.2 hs
  obtain ⟨h₁,h₂⟩ := vec_Lp hp ht
  obtain ⟨h₃,h₄⟩ := scal_Lp hp hg
  refine ⟨_,_,h₁,h₂,h₃,h₄,?_,?_,?_⟩
  · intro φ hφ
    rw [vec_integral hp ht hφ,scal_integral hp hg hφ.continuous,← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ =>
      cut_pair (hp.1 i).1 (hp.1 i).2.1 (hp.1 i).2.2 hs φ hφ
  · simp_rw [vec_sub]
    rw [vec_sq hp (fun i => (hfull i).sub (ht i)), chords, Finset.sum_div]
    exact Finset.sum_le_sum fun i _ =>
      remainder_sq (hp.1 i).1 (hp.1 i).2.1 (hp.1 i).2.2 hs
  · rw [scal_sq hp hg, chords, Finset.mul_sum]
    exact le_of_eq (Finset.sum_congr rfl fun i _ =>
      slope_sq (hp.1 i).1 (hp.1 i).2.1 (hp.1 i).2.2 hs)

end Lines
end Packing
