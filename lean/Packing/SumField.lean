-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Packing.Decomposition
public import Packing.Coefficients
public import Packing.Restrictions

@[expose] public noncomputable section
open MeasureTheory Bornology Filter Set Topology
open scoped Function
namespace Packing

namespace Lines
variable {d m : ℕ} {P : Fin m → Set (X d)} {e : Fin m → X d}
variable {F : Set (X d)} {g : Fin m → X d → ℝ}

def vec (P : Fin m → Set (X d)) (e : Fin m → X d) (g : Fin m → X d → ℝ) :=
  fun x => ∑ i, (P i).indicator (fun y => g i y • e i) x

def scal (P : Fin m → Set (X d)) (g : Fin m → X d → ℝ) :=
  fun x => ∑ i, (P i).indicator (g i) x

lemma vec_sub (P : Fin m → Set (X d)) (e : Fin m → X d)
    (g h : Fin m → X d → ℝ) (x : X d) :
    vec P e g x - vec P e h x = vec P e (fun i y => g i y - h i y) x := by
  rw [vec,vec,vec, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hx : x ∈ P i <;> simp [hx, sub_smul]

theorem vec_on (hp : pieces F P e) (g : Fin m → X d → ℝ) {x : X d} {i : Fin m}
    (hx : x ∈ P i) : vec P e g x = g i x • e i := by
  unfold vec
  rw [Finset.sum_eq_single i]
  · exact indicator_of_mem hx _
  · intro j _ hji
    exact indicator_of_notMem (fun hj => disjoint_left.mp (hp.2.1 hji) hj hx) _
  · simp

theorem scal_on (hp : pieces F P e) (g : Fin m → X d → ℝ) {x : X d} {i : Fin m}
    (hx : x ∈ P i) : scal P g x = g i x := by
  unfold scal
  rw [Finset.sum_eq_single i]
  · exact indicator_of_mem hx _
  · intro j _ hji
    exact indicator_of_notMem (fun hj => disjoint_left.mp (hp.2.1 hji) hj hx) _
  · simp

lemma vec_sq (hp : pieces F P e) (hg : ∀ i, Controlled (P i) (g i)) :
    (∫ x, ‖vec P e g x‖^2) = ∑ i, ∫ x in P i, (g i x)^2 := by
  let f := fun i => (P i).indicator (fun x => (g i x)^2)
  have hi (i : Fin m) : Integrable (f i) := (integrable_indicator_iff
    (hp.1 i).1.measurableSet).mpr ((hg i).sq.integrable (hp.1 i).1 (hp.1 i).2.1)
  calc
    _ = ∫ x, ∑ i, f i x := by
      apply integral_congr_ae
      filter_upwards with x
      by_cases hx : ∃ i, x ∈ P i
      · obtain ⟨i,hi⟩ := hx
        rw [vec_on hp g hi, norm_smul,(hp.1 i).2.2,mul_one, Real.norm_eq_abs,sq_abs]
        exact (scal_on hp (fun i y => (g i y)^2) hi).symm
      · push Not at hx
        simp [vec,f,hx]
    _ = _ := by
      rw [integral_finsetSum _ (fun i _ => hi i)]
      exact Finset.sum_congr rfl fun i _ => integral_indicator (hp.1 i).1.measurableSet

lemma scal_sq (hp : pieces F P e) (hg : ∀ i, Controlled (P i) (g i)) :
    (∫ x, (scal P g x)^2) = ∑ i, ∫ x in P i, (g i x)^2 := by
  refine Eq.trans (b := ∫ x, ‖vec P e g x‖^2) ?_ (vec_sq hp hg)
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : ∃ i, x ∈ P i
  · obtain ⟨i,hi⟩ := hx
    rw [vec_on hp g hi,scal_on hp g hi,norm_smul,(hp.1 i).2.2,mul_one,Real.norm_eq_abs,sq_abs]
  · push Not at hx
    simp [scal,vec,hx]

theorem vec_Lp (hp : pieces F P e) (hg : ∀ i, Controlled (P i) (g i)) :
    Integrable (vec P e g) ∧ MemLp (vec P e g) 2 := by
  have haux (p : ENNReal) : MemLp (vec P e g) p := by
    unfold vec
    refine memLp_finsetSum _ fun i _ => ?_
    rw [memLp_indicator_iff_restrict (hp.1 i).1.measurableSet.nullMeasurableSet]
    have : IsFiniteMeasure (volume.restrict (P i)) :=
      isFiniteMeasure_restrict.mpr (hp.1 i).2.1.measure_lt_top.ne
    obtain ⟨C,hC⟩ := (hg i).bound
    apply MemLp.of_bound (C := C)
    · exact (((hg i).meas.smul (measurable_const (a := e i))).aestronglyMeasurable)
    filter_upwards [ae_restrict_mem (hp.1 i).1.measurableSet] with x hx
    rw [norm_smul,(hp.1 i).2.2,mul_one]
    exact hC x hx
  exact ⟨memLp_one_iff_integrable.mp (haux 1), haux 2⟩

theorem scal_Lp (hp : pieces F P e) (hg : ∀ i, Controlled (P i) (g i)) :
    Integrable (scal P g) ∧ MemLp (scal P g) 2 := by
  have haux (p : ENNReal) : MemLp (scal P g) p := by
    unfold scal
    refine memLp_finsetSum _ fun i _ => ?_
    rw [memLp_indicator_iff_restrict (hp.1 i).1.measurableSet.nullMeasurableSet]
    exact (hg i).memLp (hp.1 i).1 (hp.1 i).2.1 p
  exact ⟨memLp_one_iff_integrable.mp (haux 1),haux 2⟩

end Lines
end Packing
