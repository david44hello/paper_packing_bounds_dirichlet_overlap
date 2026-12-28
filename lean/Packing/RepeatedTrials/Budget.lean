-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Repeated Fourier trials for the cube estimate in section 3.
module
public import Packing.Core
public import Packing.RepeatedTrials.Field
public import Packing.RepeatedTrials.Corrected
public import Packing.PeriodicField

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ComplexConjugate InnerProductSpace
namespace Packing.RepeatedTrials
open Classical Stability
variable {d n k r : ℕ} {R b A δ M : ℝ}

open GramFactor
open scoped ContDiff
open HeatDomain (testFunctions)
variable {G : Set (X d)} {Z : ℝ}

theorem frequency_eq (R : ℝ) (p : Lattice d) : Filler.frequency R p = wave R p := by
  ext i
  simp [Filler.frequency,wave]
  ring

theorem mode_eq (R : ℝ) (p : Lattice d) (x : X d) :
    PeriodicField.mode R p x = conj (character R p x) := by
  unfold PeriodicField.mode Filler.wave character
  rw [frequency_eq,← Complex.exp_conj,map_mul,Complex.conj_I,Complex.conj_ofReal,
    Complex.ofReal_neg,neg_mul,mul_neg]

def scalar (R : ℝ) (f : X d → ℝ) :=
  (cube d R).indicator (fun x => (f x : ℂ))

theorem scalar_mem {f : X d → ℝ} (hf : Potential (cube d R) f 1) : MemLp (scalar R f) 2 := by
  let _ := finite_cell d R
  refine (memLp_indicator_iff_restrict (cube_open d R).measurableSet.nullMeasurableSet).mpr
    (MemLp.of_bound (Complex.ofRealCLM.continuous.comp_aestronglyMeasurable hf.1) 1 ?_)
  filter_upwards [hf.2] with x hx
  change ‖(f x : ℂ)‖ ≤ 1
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hx.1]
  exact hx.2

theorem scalar_hat (R : ℝ) (f : X d → ℝ) (p : Lattice d) :
    PeriodicField.average R (scalar R f) p = hat R f p := by
  unfold PeriodicField.average PeriodicField.moment hat
  rw [← integral_indicator (cube_open d R).measurableSet]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ cube d R <;> simp [scalar,hx,mode_eq,mul_comm]

theorem Field.budget (u : Field G R Z) (hR : 0 < R) :
    Nonempty (Budget R Z u.f (PeriodicField.divCoeff R u.H)) := by
  obtain ⟨E,hE,hD,hM⟩ := PeriodicField.energy_le hR u.hH u.supH le_rfl
  refine ⟨⟨E,hE,fun p => ?_,fun I => ?_⟩⟩
  · rw [mul_comm,← frequency_eq]
    exact hD p
  · have hf := PeriodicField.hasSum_energy hR (scalar_mem u.hf) support_indicator_subset
    have he : (∫ x, ‖scalar R u.f x‖^2) = ∫ x in cube d R, u.f x ^ 2 := by
      rw [← integral_indicator (cube_open d R).measurableSet]
      apply integral_congr_ae
      filter_upwards with x
      by_cases hx : x ∈ cube d R <;> simp [scalar,hx]
    simp_rw [scalar_hat,he] at hf
    have hsum := mul_le_mul_of_nonneg_left
      (sum_le_hasSum I (fun _ _ => sq_nonneg _) hf) (pow_pos hR d).le
    rw [mul_inv_cancel_left₀ (pow_pos hR d).ne'] at hsum
    apply le_of_mul_le_mul_left _ (pow_pos hR d)
    rw [Finset.sum_add_distrib,mul_add]
    exact (add_le_add hsum (hM I)).trans u.energy

def valC (u : testFunctions G) (x : X d) : ℂ := u.val x

theorem mem_val (u : testFunctions G) : MemLp (valC u) 2 :=
  u.property.1.continuous.ofReal.memLp_of_hasCompactSupport
    (u.property.2.1.comp_left Complex.ofReal_zero)

theorem sup_val (u : testFunctions G) : Function.support (valC u) ⊆ G := by
  intro x hx
  by_contra h
  exact hx (by simp [valC,image_eq_zero_of_notMem_tsupport
    (show x ∉ tsupport u.val from fun hm => h (u.property.2.2 hm))])

theorem Field.annihilate (v : Field G R Z) (hR : 0 < R)
    (ho : IsOpen G) (hG : G ⊆ cube d R) (a : testFunctions G) :
    HasSum (fun p => (hat R v.f p - PeriodicField.divCoeff R v.H p) *
      conj (PeriodicField.moment R (valC a) p)) 0 := by
  have hf := PeriodicField.hasSum_pairing hR (mem_val a) (scalar_mem v.hf)
    ((sup_val a).trans hG) support_indicator_subset
  have he : (∫ x, conj (valC a x) * scalar R v.f x) =
      ((∫ x in G, v.f x * a.val x : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal,← integral_indicator ho.measurableSet]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ G
    · simp [valC,scalar,hG hx,hx,mul_comm]
    · have ha : valC a x = 0 := by by_contra hh; exact hx (sup_val a hh)
      simp [ha,hx]
  have hh := hf.sub (PeriodicField.hasSum_div hR v.hH v.supH hG a)
  rw [he,v.weak,sub_self] at hh
  refine hh.congr_fun fun p => ?_
  rw [scalar_hat]
  unfold valC
  ring

theorem mode_smooth (R : ℝ) (p : Lattice d) : ContDiff ℝ ∞ (PeriodicField.mode R p) := by
  let A : X d →L[ℝ] ℂ :=
    -Complex.I • (Complex.ofRealCLM.comp (innerSL ℝ (Filler.frequency R p)))
  have h : PeriodicField.mode R p = fun x => Complex.exp (A x) := by
    funext x
    simp [A, PeriodicField.mode, Filler.wave]
  rw [h]
  fun_prop

theorem int_mode (R : ℝ) (p : Lattice d) (u : testFunctions G) :
    Integrable (fun x => PeriodicField.mode R p x * valC u x) :=
  ((mode_smooth R p).continuous.mul u.property.1.continuous.ofReal).integrable_of_hasCompactSupport
    ((u.property.2.1.comp_left Complex.ofReal_zero).mul_left)

/-- Modulation of a real test by the positive exponential. The two real tests
can be inserted separately into the weak equation. -/
theorem modulated (R : ℝ) (p : Lattice d) (a : testFunctions G) :
    ∃ u v : testFunctions G, ∀ l : Lattice d,
      conj (PeriodicField.moment R (valC u) l) +
        Complex.I * conj (PeriodicField.moment R (valC v) l) =
        PeriodicField.moment R (valC a) (p-l) := by
  let mulTest (b : X d → ℝ) (hb : ContDiff ℝ ∞ b) : testFunctions G :=
    ⟨b * a.val, hb.mul a.property.1, a.property.2.1.mul_left,
      tsupport_mul_subset_right.trans a.property.2.2⟩
  let u := mulTest _ (Complex.reCLM.contDiff.comp (mode_smooth R p))
  let v := mulTest _ (Complex.imCLM.contDiff.comp (mode_smooth R p))
  have h (x : X d) :
      valC u x + Complex.I * valC v x = PeriodicField.mode R p x * valC a x := by
    change (((PeriodicField.mode R p x).re * a.val x : ℝ) : ℂ) +
      Complex.I * (((PeriodicField.mode R p x).im * a.val x : ℝ) : ℂ) = _
    push_cast
    rw [← mul_assoc,← add_mul,mul_comm Complex.I,Complex.re_add_im]
    rfl
  refine ⟨u,v,fun l => ?_⟩
  have hi (w : testFunctions G) :
      Integrable (fun x => conj (PeriodicField.mode R l x * valC w x)) :=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp (int_mode R l w)
  unfold PeriodicField.moment
  rw [← integral_conj,← integral_conj,← integral_const_mul,← integral_add (hi u) ((hi v).const_mul _)]
  apply integral_congr_ae
  filter_upwards with x
  have hr (w : testFunctions G) : conj (valC w x) = valC w x := Complex.conj_ofReal _
  have hshift : PeriodicField.mode R (p-l) x =
      PeriodicField.mode R p x * conj (PeriodicField.mode R l x) := by
    rw [mode_eq,mode_eq,mode_eq,starRingEnd_self_apply,char_difference]
  rw [map_mul,map_mul,hr,hr,hshift,mul_right_comm (PeriodicField.mode R p x),← h]
  ring

theorem Field.convolution (v : Field G R Z) (hR : 0 < R)
    (ho : IsOpen G) (hG : G ⊆ cube d R) (a : testFunctions G) (p : Lattice d) :
    HasSum (fun q => (hat R v.f (p-q) - PeriodicField.divCoeff R v.H (p-q)) *
      PeriodicField.moment R (valC a) q) 0 := by
  obtain ⟨u,w,hm⟩ := modulated R p a
  have hh := (v.annihilate hR ho hG u).add ((v.annihilate hR ho hG w).mul_left Complex.I)
  rw [mul_zero,zero_add] at hh
  apply (Equiv.subLeft p).hasSum_iff.mp
  refine hh.congr_fun fun l => ?_
  simp only [Function.comp_apply,Equiv.subLeft_apply,sub_sub_cancel,← hm]
  ring

end Packing.RepeatedTrials
