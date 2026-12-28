-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Section 3. Transverse cutoff and the high-frequency tail.
module
public import Packing.Stability.Lattice

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal Asymptotics
namespace Packing.Stability
open Classical
variable {d : ℕ} {F S : Set (X d)} {M : ℝ} {U : X d → ℝ}

namespace Radial
open Packing.Stability.Dyadic
variable {R b : ℝ}
section
variable [NeZero d]

def slabIndex (x : X d) := ⌊|x 0|⌋₊

theorem near_axis (x : X d) (t : ℝ) (h0 : |x 0 - t| ≤ 1) (hx : ‖transverse x‖ ≤ 1) :
    dist x (axial d t) ≤ 2 := by
  have he : x - axial d t = transverse x + EuclideanSpace.single 0 (x 0 - t) := by
    ext i
    by_cases hi : i = 0
    · subst i
      simp [transverse, axial]
    · simp [transverse, axial,hi]
  rw [dist_eq_norm, he]
  refine (norm_add_le _ _).trans ?_
  rw [PiLp.norm_single, Real.norm_eq_abs]
  linarith

theorem slab_card (hR : 1 ≤ R) (I : Finset (Lattice d)) (j : ℕ)
    (hs : ∀ p ∈ I, slabIndex (wave R p) = j) (ht : ∀ p ∈ I, ‖transverse (wave R p)‖ ≤ 1) :
    (I.card : ℝ) ≤ 2 * 3^d * R^d := by
  let P := fun p : Lattice d => 0 ≤ wave R p 0
  have hj (p) (h : p ∈ I) : (j : ℝ) ≤ |wave R p 0| ∧ |wave R p 0| < j + (1 : ℝ) := by
    rw [← hs p h]
    exact ⟨Nat.floor_le (abs_nonneg _), Nat.lt_floor_add_one _⟩
  have hpos := ball_card hR (I.filter P) (axial d j) (by norm_num : (0:ℝ) ≤ 2) (by
    intro p hp
    obtain ⟨hip,hp'⟩ := Finset.mem_filter.mp hp
    have h := hj p hip
    rw [abs_of_nonneg hp'] at h
    exact near_axis _ _ (abs_le.mpr ⟨by linarith,by linarith⟩) (ht p hip))
  have hneg := ball_card hR (I.filter (fun p => ¬ P p)) (axial d (-j)) (by norm_num : (0:ℝ) ≤ 2) (by
    intro p hp
    obtain ⟨hip,hp'⟩ := Finset.mem_filter.mp hp
    have h := hj p hip
    rw [abs_of_neg (lt_of_not_ge hp')] at h
    exact near_axis _ _ (abs_le.mpr ⟨by linarith,by linarith⟩) (ht p hip))
  have hc := congrArg (fun m : ℕ => (m:ℝ)) (Finset.card_filter_add_card_filter_not (s := I) P)
  norm_num at hpos hneg
  push_cast at hc
  linarith

def step (j : ℕ) : ℝ := ((j:ℝ) + 1)⁻¹ - ((j:ℝ) + 2)⁻¹

theorem step_formula (j : ℕ) : step j = 1 / (((j:ℝ)+1) * ((j:ℝ)+2)) := by
  unfold step
  field_simp
  ring

theorem step_nonneg (j : ℕ) : 0 ≤ step j := by
  rw [step_formula]
  positivity

theorem sum_step (n : ℕ) : (∑ j ∈ Finset.range n, step j) ≤ 1 := by
  have he : (∑ j ∈ Finset.range n, step j) = 1 - ((n:ℝ)+1)⁻¹ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, step, Nat.cast_succ, add_assoc (n:ℝ)]
      norm_num
  rw [he]
  exact sub_le_self _ (by positivity)

theorem tail_point (κ : Cutoffs) {p : Lattice d} (h : 1 ≤ |dispersion R p|) (j : ℕ)
    (hj : slabIndex (wave R p) = j) :
    cutWeight κ R p / |dispersion R p| ≤ 8 * step j := by
  have hn : (j:ℝ) ≤ ‖wave R p‖ := by
    rw [← hj]
    exact (Nat.floor_le (abs_nonneg _)).trans (by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (wave R p) (0:Fin d))
  have hsq : (j:ℝ)^2 - 1 ≤ |dispersion R p| :=
    le_trans (sub_le_sub (pow_le_pow_left₀ (by positivity) hn 2) le_rfl)
      (le_abs_self _)
  have hle : ((j:ℝ) + 1)*((j:ℝ) + 2) ≤ 8 * |dispersion R p| := by
    by_cases hj : j ≤ 1
    · have hh : (j:ℝ) ≤ 1 := by exact_mod_cast hj
      nlinarith [Nat.cast_nonneg (α := ℝ) j]
    · have hh : (2:ℝ) ≤ j := by exact_mod_cast (show 2 ≤ j by omega)
      nlinarith
  have hcut : cutWeight κ R p ≤ 1 := pow_le_one₀ (κ.rangeP _).1 (κ.rangeP _).2
  rw [step_formula, ← mul_div_assoc, mul_one]
  exact (div_le_div_iff₀ (zero_lt_one.trans_le h) (by positivity)).mpr
    ((mul_le_of_le_one_left (by positivity) hcut).trans hle)

theorem tail_sum (κ : Cutoffs) (hR : 1 ≤ R) (I : Finset (Lattice d)) :
    (∑ p ∈ I.filter (fun p => 1 ≤ |dispersion R p|),
      cutWeight κ R p / |dispersion R p|) ≤ 16 * 3^d * R^d := by
  let T := I.filter fun p => 1 ≤ |dispersion R p|
  let U := T.filter fun p => ‖transverse (wave R p)‖ ≤ 1
  let f (p : Lattice d) := cutWeight κ R p / |dispersion R p|
  have he : (∑ p ∈ T, f p) = ∑ p ∈ U, f p := by
    refine (Finset.sum_subset (Finset.filter_subset _ T) ?_).symm
    intro p hp hnot
    have hh : 1 < ‖transverse (wave R p)‖ :=
      lt_of_not_ge fun h => hnot (Finset.mem_filter.mpr ⟨hp,h⟩)
    have hz := κ.far (‖transverse (wave R p)‖^2) (by nlinarith)
    simp [f, cutWeight, hz]
  let g := fun p : Lattice d => slabIndex (wave R p)
  let n := U.sup g + 1
  have hg : Set.MapsTo g U (Finset.range n) := fun p hp =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := g) hp))
  calc
    _ = ∑ p ∈ U, f p := he
    _ = ∑ j ∈ Finset.range n, ∑ p ∈ U.filter (fun p => g p = j), f p :=
      (Finset.sum_fiberwise_of_maps_to hg f).symm
    _ ≤ ∑ j ∈ Finset.range n, 2 * 3^d * R^d * (8 * step j) := by
      refine Finset.sum_le_sum fun j _ => ?_
      let W := U.filter (fun p => g p = j)
      have hU (p) (hp : p ∈ W) : p ∈ T ∧ ‖transverse (wave R p)‖ ≤ 1 :=
        Finset.mem_filter.mp (Finset.mem_filter.mp hp).1
      have hw (p) (hp : p ∈ W) : g p = j := (Finset.mem_filter.mp hp).2
      have hcard := slab_card hR W j hw (fun p hp => (hU p hp).2)
      refine le_trans (Finset.sum_le_sum (s := W) (g := fun _ => 8 * step j) ?_) ?_
      · exact fun p hp => tail_point κ (Finset.mem_filter.mp (hU p hp).1).2 j (hw p hp)
      · rw [Finset.sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hcard (mul_nonneg (by norm_num) (step_nonneg j))
    _ ≤ _ := by
      simp_rw [← Finset.mul_sum]
      have hp := zero_lt_one.trans_le hR
      linarith only [mul_le_mul_of_nonneg_left (sum_step n) (show 0 ≤ 3^d * R^d by positivity)]

end


theorem widths (hb : b ∈ Ioo (0 : ℝ) (1/8)) :
    ∃ m : ℕ, (m : ℝ) ≤ (1 + (Real.log 2)⁻¹) * logFactor b ∧ 1 ≤ width b m := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog := Real.log_nonpos hb.1.le (show b ≤ 1 by linarith [hb.2])
  let t := -Real.log b / Real.log 2
  have ht : 0 ≤ t := div_nonneg (neg_nonneg.mpr hlog) hl.le
  refine ⟨⌈t⌉₊, ?_, ?_⟩
  · refine (Nat.ceil_lt_add_one ht).le.trans ?_
    rw [logFactor_eq hb.1]
    unfold t
    field_simp
    nlinarith
  · have hp := hb.1
    have hw : 0 < width b ⌈t⌉₊ := by unfold width; positivity
    rw [← Real.log_le_log_iff one_pos hw, width, Real.log_one, Real.log_mul hp.ne' (by positivity),
      Real.log_pow]
    linarith [(div_le_iff₀ hl).mp (show -Real.log b / Real.log 2 ≤ (⌈t⌉₊ : ℝ) from Nat.le_ceil t)]

/-- All lattice estimates for the signed input resolvent. -/
theorem counts (hd : 1 ≤ d) (κ : Cutoffs) : ∃ A : ℝ, 0 < A ∧ Counts d κ A := by
  let inst : NeZero d := ⟨by omega⟩
  let A := 1 + (Real.log 2)⁻¹ + bandCost d + 16 * (3:ℝ)^d
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hband : 0 < bandCost d := by unfold bandCost; positivity
  have h1 : 1 + (Real.log 2)⁻¹ ≤ A := by unfold A; linarith [pow_pos (by norm_num : (0:ℝ) < 3) d]
  have h2 : bandCost d ≤ A := by
    unfold A
    linarith [inv_pos.mpr hlog,pow_pos (by norm_num : (0:ℝ) < 3) d]
  have h3 : 16 * (3:ℝ)^d ≤ A := by unfold A; linarith [inv_pos.mpr hlog]
  refine ⟨A,hband.trans_le h2,?_⟩
  intro M hM
  refine ⟨(Real.sqrt (4*(M+1) + 1) + 1)^d, by positivity, ?_⟩
  intro b hb
  obtain ⟨m,hm,hwidth⟩ := widths hb
  have hl := logFactor_ge (show b ∈ Ioc (0 : ℝ) 1 from ⟨hb.1,by linarith [hb.2]⟩)
  refine ⟨m,hm.trans (mul_le_mul_of_nonneg_right h1 (zero_le_one.trans hl)),hwidth,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop b⁻¹] with R hR hb'
  intro I hI
  have hRp := zero_lt_one.trans_le hR
  have hbp := hb.1
  refine ⟨ball_card hR I 0 (Real.sqrt_nonneg _) ?_,?_,(tail_sum κ hR I).trans
    (mul_le_mul_of_nonneg_right h3 (pow_nonneg hRp.le d))⟩
  · intro p hp
    rw [dist_zero_right]
    exact Real.le_sqrt_of_sq_le (by have := hI p hp; unfold dispersion at this; linarith)
  · intro i _
    have hwi : b ≤ width b i := le_mul_of_one_le_right hb.1.le (one_le_pow₀ (by norm_num))
    have hbi := (inv_anti₀ (inv_pos.mpr hbp) hb')
    rw [inv_inv] at hbi
    refine le_trans (band_card hR _ (hbi.trans hwi) ?_)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (by positivity))
        (hbp.le.trans hwi))
    intro p hp
    obtain ⟨_,h,h'⟩ := Finset.mem_filter.mp hp
    exact ⟨h.2,h'⟩

theorem sums (hd : 1 ≤ d) (κ : Cutoffs) : ∃ H : ℝ, 0 < H ∧ RadialSums d κ H := by
  obtain ⟨A,hA,h⟩ := counts hd κ
  exact ⟨_,add_pos (shellCost_pos hA) hA, estimates hA h⟩

end Radial
end Packing.Stability
