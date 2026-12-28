-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Packing.Core
public import Packing.PhaseCosts.Fubini

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
namespace Packing.PhaseCosts
open Classical Stability GramFactor Stability.Fourier Stability.Diagonal
variable {d : ℕ} {R τ M l : ℝ} {κ : Cutoffs} {f U : X d → ℝ}

variable {h : ℝ} {n j : ℕ} {F : X (d+1) → ℝ}

abbrev part (h : ℝ) (j : ℕ) := (volume : Measure ℝ).restrict (interval h j)

def bin (h : ℝ) (j : ℕ) (F : X (d+1) → ℝ) (y : X d) :=
  (∫ t, F (pack t y) ∂part h j) / h

theorem part_sub (hh : 0 < h) (hR : (n:ℝ)*h = R) (hj : j < n) :
    interval h j ⊆ Ioo 0 R := by
  intro t ht
  have hle : (j:ℝ)+1 ≤ n := by exact_mod_cast hj
  exact ⟨lt_of_le_of_lt (by positivity) ht.1,
    ht.2.trans_le ((mul_le_mul_of_nonneg_right hle hh.le).trans_eq hR)⟩

theorem sum_parts {α : Type} [NormedAddCommGroup α] [NormedSpace ℝ α] [CompleteSpace α]
    {a : ℝ → α} (hh : 0 < h) (hR : (n:ℝ)*h = R)
    (ha : Integrable a (line R)) :
    (∑ j ∈ Finset.range n, ∫ t, a t ∂part h j) = ∫ t, a t ∂line R := by
  let b := fun j : ℕ => (j:ℝ)*h
  have h1 (j : ℕ) : b j ≤ b (j+1) := by
    unfold b
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ j) hh.le
  have h2 (j : ℕ) : (∫ t, a t ∂part h j) = ∫ t in b j..b (j+1), a t := by
    rw [intervalIntegral.integral_of_le (h1 j),integral_Ioc_eq_integral_Ioo]
    simp [part,interval,b]
  have h0 : 0 ≤ R := hR ▸ mul_nonneg (Nat.cast_nonneg _) hh.le
  simp_rw [h2]
  rw [intervalIntegral.sum_integral_adjacent_intervals (a := b) (n := n),
    show b 0 = 0 by simp [b],show b n = R from hR,
    intervalIntegral.integral_of_le h0,integral_Ioc_eq_integral_Ioo]
  intro j hj
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (h1 j)]
  change IntegrableOn a (Ioo 0 R) at ha
  refine ha.mono_set ?_
  simpa [b,interval] using part_sub hh hR hj

theorem part_int (hh : 0 < h) (hR : (n:ℝ)*h = R) (hj : j < n)
    (hf : Potential (cube (d+1) R) F M) :
    Integrable (Function.uncurry fun t y => F (pack t y)) ((part h j).prod (cell d R)) := by
  let _ := finite_cell d R
  refine ((pack_preserving d R).integrable_comp_of_integrable (pot_int hf)).mono_measure ?_
  rw [part,line,cell,Measure.prod_restrict,Measure.prod_restrict]
  exact Measure.restrict_mono (Set.prod_mono (part_sub hh hR hj) Set.Subset.rfl) le_rfl

theorem bin_bounds (hh : 0 < h) (hR : (n:ℝ)*h = R) (hj : j < n)
    (hf : Potential (cube (d+1) R) F M) :
    Potential (cube d R) (bin h j F) M := by
  let _ := finite_cell d R
  have hi := part_int hh hR hj hf
  refine ⟨(hi.integral_prod_right.div_const h).aestronglyMeasurable,?_⟩
  have h1 := Measure.ae_ae_of_ae_prod
    (Measure.measurePreserving_swap.quasiMeasurePreserving.ae
      ((pack_preserving d R).quasiMeasurePreserving.ae hf.2))
  filter_upwards [hi.prod_left_ae,h1] with y hy hy'
  have hy'' : ∀ᵐ t ∂part h j, F (pack t y) ∈ Icc 0 M :=
    Filter.Eventually.filter_mono (ae_mono (Measure.restrict_mono (part_sub hh hR hj) le_rfl)) hy'
  let _ : IsFiniteMeasure (part h j) := by unfold part interval; infer_instance
  have hc : (∫ _t, M ∂part h j) = h * M := by
    simp only [part,interval,setIntegral_const,Real.volume_real_Ioo,smul_eq_mul]
    rw [show ((j:ℝ)+1)*h - j*h = h by ring,max_eq_left hh.le]
  exact ⟨div_nonneg (integral_nonneg_of_ae (hy''.mono fun _ h => h.1)) hh.le,
    (div_le_iff₀' hh).mpr ((integral_mono_ae hy (integrable_const M)
      (hy''.mono fun _ h => h.2)).trans_eq hc)⟩

theorem bin_mass (hr : 0 < R) (hh : 0 < h) (hR : (n:ℝ)*h = R)
    (hf : Potential (cube (d+1) R) F M) :
    (∑ j ∈ Finset.range n, h * Stability.average R (bin h j F)) =
      R * Stability.average R F := by
  let _ := finite_cell d R
  have hi := (pack_preserving d R).integrable_comp_of_integrable (pot_int hf)
  rw [← split_average hr (pot_int hf)]
  have ha : Integrable (fun t => Stability.average R (fun y => F (pack t y))) (line R) :=
    hi.integral_prod_left.div_const _
  rw [← sum_parts hh hR ha]
  refine Finset.sum_congr rfl fun j hj => ?_
  have h' := part_int hh hR (Finset.mem_range.mp hj) hf
  unfold Stability.average bin
  rw [integral_div,integral_div,← integral_integral_swap h']
  field_simp

def jump (R h : ℝ) (F : X d → ℝ) (x : X d) := |F (slide R h x) - F x|

theorem jump_bounds (hr : 0 < R) (h : ℝ) (hf : Potential (cube d R) f 1) :
    Potential (cube d R) (jump R h f) 1 := by
  have hm := (wrap_preserving hr (axial d (-h))).quasiMeasurePreserving
  refine ⟨((hf.1.comp_quasiMeasurePreserving hm).sub hf.1).norm.congr (by
    filter_upwards with x
    exact Real.norm_eq_abs _),?_⟩
  filter_upwards [hf.2,hm.ae hf.2] with x hx hx'
  change f (slide R h x) ∈ Icc (0:ℝ) 1 at hx'
  exact ⟨abs_nonneg _,abs_le.mpr ⟨by linarith [hx.1,hx.2,hx'.1],by linarith [hx.1,hx'.2]⟩⟩

theorem sum_jumps (κ : Cutoffs) (hr : 0 < R) (hh : 0 < h) (hR : (n:ℝ)*h = R)
    (hf : Potential (cube (d+1) R) F 1) :
    (∑ j ∈ Finset.range (n-1), Stability.average R
      (bin h j (jump R h (smoothField κ R F)))) ≤ variation κ * (R * Stability.average R F) := by
  have hU := jump_bounds hr h (smoothing κ hr hf).1
  apply le_of_mul_le_mul_left _ hh
  rw [Finset.mul_sum]
  have hs := bin_mass hr hh hR hU
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (Nat.sub_le n 1)) (fun j hj _ => mul_nonneg hh.le
      (mean_nonneg hr (bin_bounds hh hR (Finset.mem_range.mp hj) hU)))) ?_
  rw [hs]
  exact (mul_le_mul_of_nonneg_left (smooth_translation κ hr hf hh) hr.le).trans_eq (by ring)

theorem part_next {a : ℝ → ℝ} (hh : 0 < h) (j : ℕ) :
    (∫ t, a t ∂part h (j+1)) = ∫ t, a (t+h) ∂part h j := by
  have hle (i : ℕ) : i*h ≤ ((i:ℝ)+1)*h := by linarith
  unfold part interval
  rw [← integral_Ioc_eq_integral_Ioo,← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (hle (j+1)),← intervalIntegral.integral_of_le (hle j),
    intervalIntegral.integral_comp_add_right,Nat.cast_add,Nat.cast_one]
  ring_nf

theorem bin_jump (hr : 0 < R) (hh : 0 < h) (hR : (n:ℝ)*h = R) (hj : j < n-1)
    (hf : Potential (cube (d+1) R) F M) :
    ∀ᵐ y ∂cell d R, |bin h (j+1) F y - bin h j F y| ≤ bin h j (jump R h F) y := by
  let _ := finite_cell d R
  have hi := part_int hh hR (show j < n by omega) hf
  have hi' := part_int hh hR (show j < n by omega)
    (show Potential (cube (d+1) R) (fun z => F (slide R h z)) M from
      let hm := (wrap_preserving hr (axial (d+1) (-h))).quasiMeasurePreserving
      ⟨hf.1.comp_quasiMeasurePreserving hm,hm.ae hf.2⟩)
  filter_upwards [hi.prod_left_ae,hi'.prod_left_ae,
    ae_restrict_mem (cube_open d R).measurableSet] with y hy hy' hy0
  have he : (∫ t, F (pack t y) ∂part h (j+1)) = ∫ t, F (slide R h (pack t y)) ∂part h j := by
    rw [part_next (a := fun t => F (pack t y)) hh]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    have ht' : t+h ∈ interval h (j+1) := by
      unfold interval at ht ⊢
      rw [Nat.cast_add,Nat.cast_one]
      exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
    rw [slide_pack hr (part_sub hh hR (by omega) ht') hy0]
  simp only [Function.uncurry] at hy hy'
  rw [bin,bin,bin,← sub_div,abs_div,abs_of_pos hh,he,← integral_sub hy' hy]
  refine div_le_div_of_nonneg_right ?_ hh.le
  simpa only [Real.norm_eq_abs,jump] using
    norm_integral_le_integral_norm (μ := part h j)
      (fun t => F (slide R h (pack t y)) - F (pack t y))

end Packing.PhaseCosts
