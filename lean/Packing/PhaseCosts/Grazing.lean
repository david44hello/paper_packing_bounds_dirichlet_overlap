-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Packing.Core
public import Packing.Stability.FreeTrace

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
namespace Packing.PhaseCosts
open Classical Stability Stability.Radial Stability.Diagonal
variable {d : ℕ} {R τ M l : ℝ} {κ : Cutoffs} {f U : X d → ℝ}

def tailMode (p : Stability.Lattice (d+1)) : Stability.Lattice d := fun i => p i.succ

def headMode (p : Stability.Lattice (d+1)) : Stability.Lattice 1 := fun _ => p 0

theorem wave_sq (R : ℝ) (p : Stability.Lattice (d+1)) :
    ‖wave R p‖^2 = (wave R p 0)^2 + ‖wave R (tailMode p)‖^2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ, EuclideanSpace.norm_sq_eq]
  rw [Real.norm_eq_abs, sq_abs]
  rfl

theorem transverse_sq (R : ℝ) (p : Stability.Lattice (d+1)) :
    ‖transverse (wave R p)‖^2 = ‖wave R (tailMode p)‖^2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ, EuclideanSpace.norm_sq_eq]
  simp [transverse, wave, tailMode]

theorem band_pos (d : ℕ) : 0 < bandCost d := by unfold bandCost; positivity

/-- On each shell starting at t, charge a multiple of √t. The geometric sum is
bounded independently of the smallest allowed width. -/
theorem sum_quarters {ι : Type} (s w : ι → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (I : Finset ι) (hs : ∀ i ∈ I, 0 < s i ∧ s i ≤ 1)
    (charge : ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ J : Finset ι, J ⊆ I →
      (∀ i ∈ J, t ≤ s i ∧ s i < 4*t) → (∑ i ∈ J, w i) ≤ C * Real.sqrt t) :
    (∑ i ∈ I, w i) ≤ 2 * C := by
  suffices h : ∀ J : Finset ι, J ⊆ I → ∀ t : ℝ, 0 ≤ t → t ≤ 4 →
      (∀ i ∈ J, t ≤ s i) → (∑ i ∈ J, w i) ≤ C * (2 - Real.sqrt t) by
    simpa [mul_comm] using h I (Finset.Subset.refl _) 0 le_rfl (by norm_num)
      (fun i hi => (hs i hi).1.le)
  intro J
  induction J using Finset.strongInductionOn with
  | _ J ih =>
    intro hJ t ht ht' hlow
    rcases J.eq_empty_or_nonempty with rfl | hne
    · rw [Finset.sum_empty]
      exact mul_nonneg hC (sub_nonneg.mpr (Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩))
    obtain ⟨a,ha,hmin⟩ := Finset.exists_min_image J s hne
    obtain ⟨ha₀,ha₁⟩ := hs a (hJ ha)
    let P := fun i => s i < 4 * s a
    have hlt : J.filter (fun i => ¬ P i) ⊂ J :=
      Finset.filter_ssubset.mpr ⟨a,ha,not_not.mpr (show s a < 4 * s a by linarith)⟩
    have h1 := charge (s a) ha₀ ha₁ (J.filter P) ((Finset.filter_subset _ _).trans hJ)
      (fun i hi => ⟨hmin i (Finset.mem_filter.mp hi).1,(Finset.mem_filter.mp hi).2⟩)
    have h2 := ih _ hlt (hlt.1.trans hJ) (4 * s a) (by positivity) (by linarith)
      (fun i hi => le_of_not_gt (Finset.mem_filter.mp hi).2)
    rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4), show Real.sqrt 4 = 2 by norm_num] at h2
    rw [← Finset.sum_filter_add_sum_filter_not J P]
    linarith only [h1,h2,mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hlow a ha)) hC]

/-- Uniform transverse trace bound, with no reciprocal power of τ in the constant. -/
theorem inner_sum (hr : 1 ≤ R) (hτ : R⁻¹ ≤ τ) (I : Finset (Stability.Lattice d))
    (hi : ∀ p ∈ I, ‖wave R p‖^2 < 1 - τ) :
    (∑ p ∈ I, (Real.sqrt (1 - ‖wave R p‖^2))⁻¹) ≤ 8 * bandCost d * R^d := by
  let s := fun p : Stability.Lattice d => 1 - ‖wave R p‖^2
  have hr' := zero_lt_one.trans_le hr
  have hp := (inv_pos.mpr hr').trans_le hτ
  have hc := band_pos d
  have hs (i) (h : i ∈ I) : 0 < s i ∧ s i ≤ 1 := by
    unfold s
    exact ⟨by linarith [hi i h],sub_le_self _ (sq_nonneg _)⟩
  rw [show 8 * bandCost d * R^d = 2 * (4 * bandCost d * R^d) by ring]
  apply sum_quarters s _ (by positivity) I hs
  intro t ht _ J hJ hj
  rcases J.eq_empty_or_nonempty with rfl|hne
  · rw [Finset.sum_empty]; positivity
  obtain ⟨a,ha⟩ := hne
  have hm : R⁻¹ ≤ 4*t := by
    have h := (hj a ha).2
    unfold s at h
    linarith [hi a (hJ ha)]
  have hcard : (J.card : ℝ) ≤ bandCost d * R^d * (4*t) := by
    by_cases hz : 1 ≤ 4*t
    · have hball := ball_card hr J 0 (by norm_num : (0:ℝ) ≤ 1) (by
        intro p h
        rw [dist_zero_right]
        nlinarith [hi p (hJ h)])
      norm_num at hball
      have hpow : (2:ℝ)^d ≤ 3^d := by gcongr; norm_num
      have h' : (2:ℝ)^d ≤ bandCost d := by
        unfold bandCost
        linarith [show (0:ℝ) ≤ 3^d by positivity,show 0 ≤ (d:ℝ) * 4^d by positivity]
      exact hball.trans ((mul_le_mul_of_nonneg_right h' (by positivity)).trans
        (le_mul_of_one_le_right (by positivity) hz))
    · refine band_card hr J hm fun i h => ?_
      have he : deviation (wave R i) = s i := by
        unfold deviation s
        rw [abs_sub_comm,abs_of_pos (hs i (hJ h)).1]
      rw [he]
      constructor <;> linarith [(hj i h).2]
  refine (Finset.sum_le_sum (g := fun _ => (Real.sqrt t)⁻¹)
    (fun i h => inv_anti₀ (Real.sqrt_pos.mpr ht) (Real.sqrt_le_sqrt (hj i h).1))).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hcard (by positivity : 0 ≤ (Real.sqrt t)⁻¹)).trans ?_
  rw [← div_eq_mul_inv, div_le_iff₀ (Real.sqrt_pos.mpr ht), mul_assoc _ (Real.sqrt t),
    ← sq, Real.sq_sqrt ht.le]
  exact le_of_eq (by ring)

/-- Count the thin axial interval after changing the lattice scale by √t. -/
theorem head_card {t : ℝ} (hr : 1 ≤ R) (ht : 0 < t) (ht' : t ≤ 1)
    (hm : R⁻¹ ≤ 4*t) (J : Finset (Stability.Lattice (d+1)))
    (hj : ∀ p ∈ J, (wave R p 0)^2 ≤ 8*t) :
    ((J.image headMode).card : ℝ) ≤ 8 * R * Real.sqrt t := by
  have hr' := zero_lt_one.trans_le hr
  have hq := Real.sqrt_pos.mpr ht
  have hsq := Real.sq_sqrt ht.le
  have hmesh : 1 ≤ R * (4 * Real.sqrt t) := by
    have hs : t ≤ Real.sqrt t := by nlinarith
    rw [← inv_le_iff_one_le_mul₀' hr']
    linarith
  have h := ball_card hmesh (J.image headMode) 0 (by norm_num : (0:ℝ) ≤ 1) (by
    intro i hi
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hi
    rw [dist_zero_right]
    apply le_of_sq_le_sq _ zero_le_one
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]
    have he : wave (R * (4 * Real.sqrt t)) (headMode p) 0 =
        wave R p 0 / (4 * Real.sqrt t) := by
      unfold wave headMode
      field_simp
    rw [he,div_pow,div_le_iff₀ (by positivity : 0 < (4 * Real.sqrt t)^2),mul_pow,hsq]
    linarith [hj p hp])
  exact h.trans_eq (by ring)

/-- The axial and transverse restrictions cost √t and t respectively. -/
theorem grazing_card {t : ℝ} (hr : 1 ≤ R) (hτ : R⁻¹ ≤ τ)
    (ht : 0 < t) (ht' : t ≤ 1) (J : Finset (Stability.Lattice (d+1)))
    (hj : ∀ p ∈ J, 1 - τ ≤ ‖wave R (tailMode p)‖^2 ∧ τ ≤ dispersion R p ∧
      dispersion R p < 1 ∧ dispersion R p < 4*t) :
    (J.card : ℝ) ≤ 32 * bandCost d * R^(d+1) * Real.sqrt t * t := by
  have hr' := zero_lt_one.trans_le hr
  have hp := (inv_pos.mpr hr').trans_le hτ
  have hc := band_pos d
  rcases J.eq_empty_or_nonempty with rfl|hne
  · simp only [Finset.card_empty,Nat.cast_zero]; positivity
  obtain ⟨a,ha⟩ := hne
  have htau := (hj a ha).2.1.trans_lt (hj a ha).2.2.2
  have hm := hτ.trans htau.le
  have hx := head_card hr ht ht' hm J (by
    intro p h
    obtain ⟨htail,_,_,h4⟩ := hj p h
    rw [dispersion,wave_sq] at h4
    linarith)
  have hy := band_card hr (J.image tailMode) hm (by
    intro i h
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨htail,hτ',h1,h4⟩ := hj p hp
    rw [dispersion,wave_sq] at h1 h4
    have hτ1 := hτ'.trans_lt (hj p hp).2.2.1
    unfold deviation
    constructor <;> rw [abs_lt] <;> constructor <;> linarith [sq_nonneg (wave R p 0)])
  have hc' : J.card ≤ ((J.image headMode) ×ˢ (J.image tailMode)).card := by
    refine Finset.card_le_card_of_injOn (fun p => (headMode p,tailMode p))
      (fun i hi => Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hi,
        Finset.mem_image_of_mem _ hi⟩) ?_
    intro i _ j _ he
    ext k
    cases k using Fin.cases with
    | zero => exact congrFun (congrArg Prod.fst he) 0
    | succ k => exact congrFun (congrArg Prod.snd he) k
  rw [Finset.card_product] at hc'
  refine le_trans (show (J.card : ℝ) ≤ ((J.image headMode).card : ℝ) *
    (J.image tailMode).card by exact_mod_cast hc') ?_
  refine (mul_le_mul hx hy (by positivity) (by positivity)).trans_eq ?_
  rw [pow_succ]
  ring

def outerConstant (d : ℕ) (M : ℝ) :=
  64 * bandCost d + (Real.sqrt (8*M+1) + 1)^(d+1)

theorem outerConstant_pos (d : ℕ) (M : ℝ) : 0 < outerConstant d M := by
  have := band_pos d
  unfold outerConstant
  positivity

/-- Outer resolvent trace for the finite low-frequency inputs of Lemma 3.3. -/
theorem outer_sum (hr : 1 ≤ R) (hτ : R⁻¹ ≤ τ) (I : Finset (Stability.Lattice (d+1)))
    (hi : ∀ p ∈ I, 1 - τ ≤ ‖wave R (tailMode p)‖^2 ∧ τ ≤ dispersion R p ∧
      dispersion R p ≤ 8*M) :
    (∑ p ∈ I, (dispersion R p)⁻¹) ≤ outerConstant d M * R^(d+1) := by
  have hr' := zero_lt_one.trans_le hr
  have hp := (inv_pos.mpr hr').trans_le hτ
  have hc := band_pos d
  let P := fun p : Stability.Lattice (d+1) => dispersion R p < 1
  rw [← Finset.sum_filter_add_sum_filter_not I P,outerConstant,add_mul]
  refine add_le_add ?_ ?_
  · rw [show 64 * bandCost d * R^(d+1) = 2 * (32 * bandCost d * R^(d+1)) by ring]
    apply sum_quarters (dispersion R) _ (by positivity)
    · intro i h
      obtain ⟨hi',hp'⟩ := Finset.mem_filter.mp h
      exact ⟨hp.trans_le (hi i hi').2.1,le_of_lt hp'⟩
    intro t ht ht' J hJ hj
    have hcard := grazing_card hr hτ ht ht' J (by
      intro p h
      obtain ⟨hi',hp'⟩ := Finset.mem_filter.mp (hJ h)
      exact ⟨(hi p hi').1,(hi p hi').2.1,hp',(hj p h).2⟩)
    refine (Finset.sum_le_sum (g := fun _ => t⁻¹)
      (fun p h => inv_anti₀ ht (hj p h).1)).trans ?_
    rw [Finset.sum_const,nsmul_eq_mul,← div_eq_mul_inv,div_le_iff₀ ht]
    exact hcard
  · refine (Finset.sum_le_sum (g := fun _ => (1:ℝ))
      (fun p h => inv_le_one_of_one_le₀ (le_of_not_gt (Finset.mem_filter.mp h).2))).trans ?_
    rw [Finset.sum_const,nsmul_eq_mul,mul_one]
    refine ball_card hr _ 0 (Real.sqrt_nonneg _) fun p h => ?_
    rw [dist_zero_right]
    apply Real.le_sqrt_of_sq_le
    have hu := (hi p (Finset.mem_filter.mp h).1).2.2
    unfold dispersion at hu
    linarith

end Packing.PhaseCosts
