-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Packing.Core
public import Packing.GramFactor
public import Packing.PhaseCosts.Grazing

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
namespace Packing.PhaseCosts
open Classical Stability Stability.Radial Stability.Fourier Stability.Diagonal
variable {d : ℕ} {R τ M l : ℝ} {κ : Cutoffs} {f U : X d → ℝ}

/-- Hilbert-Schmidt cut on the output. Its composition with the column map
is a family of constraints directly on the initial Fourier coefficients. -/
theorem gram_cut {ι : Type} {n : ℕ} (I : Finset ι) (Z : ι → Output n) (s : ι → ℝ)
    (hs : ∀ i ∈ I, 0 < s i) :
    ∃ m : ℕ, (m:ℝ) ≤ 8 * ∑ i ∈ I, (s i)⁻¹ * ‖Z i‖^2 ∧
      ∃ cut : (ι → ℂ) →ₗ[ℂ] Block m, ∀ x, cut x = 0 →
        8 * ‖push I Z x‖^2 ≤ form I s x := by
  let q := fun u : Output n => ∑ i ∈ I, (s i)⁻¹ * ‖inner ℂ u (Z i)‖^2
  have scale (a : ℂ) (u : Output n) : q (a • u) = ‖a‖^2 * q u := by
    unfold q
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_smul_left, norm_mul, RCLike.norm_conj, mul_pow, mul_left_comm]
  have budget (k : ℕ) (v : Fin k → Output n) (hv : Orthonormal ℂ v) :
      (∑ j, q (v j)) ≤ ∑ i ∈ I, (s i)⁻¹ * ‖Z i‖^2 := by
    unfold q
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hv.sum_inner_products_le (Z i)) (inv_nonneg.mpr (hs i hi).le)
  obtain ⟨m,hm,L,hL⟩ := trace_threshold (by norm_num : (0:ℝ) < 1/8) q scale budget
  refine ⟨m,by linarith,L.comp (push I Z),?_⟩
  intro x hx
  let u := push I Z x
  have hq := hL u hx
  have h1 : ‖u‖^2 ≤ ∑ i ∈ I, ‖x i‖ * ‖inner ℂ u (Z i)‖ := by
    calc
      _ = ‖inner ℂ u (push I Z x)‖ := by
        change _ = ‖inner ℂ u u‖
        rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
          abs_of_nonneg (norm_nonneg _)]
      _ = ‖∑ i ∈ I, x i * inner ℂ u (Z i)‖ := by
        simp only [push,LinearMap.sum_apply,LinearMap.smulRight_apply,LinearMap.proj_apply,
          _root_.inner_sum,inner_smul_right]
      _ ≤ _ := by simpa only [norm_mul] using
        norm_sum_le I (fun i => x i * inner ℂ u (Z i))
  have h2 : 16 * (∑ i ∈ I, ‖x i‖ * ‖inner ℂ u (Z i)‖) ≤ form I s x + 64 * q u := by
    unfold form q
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i hi => ?_
    have hp := hs i hi
    field_simp
    nlinarith only [sq_nonneg (s i * ‖x i‖ - 8 * ‖inner ℂ u (Z i)‖)]
  change 8 * ‖u‖^2 ≤ _
  linarith only [hq,h1,h2]

theorem potential_cut (hr : 0 < R) (hu : Potential (cube d R) U M)
    (I : Finset (Stability.Lattice d)) (hs : ∀ i ∈ I, 0 < dispersion R i) :
    ∃ m : ℕ, (m:ℝ) ≤ 8 * (∑ i ∈ I, (dispersion R i)⁻¹) * Stability.average R U ∧
      ∃ cut : (Stability.Lattice d → ℂ) →ₗ[ℂ] Block m, ∀ x, cut x = 0 →
        8 * potentialForm R U (embed I x) ≤ form I (dispersion R) x := by
  obtain ⟨n,Z,hZ⟩ := GramFactor.weighted_coordinates I hr zero_le_one hu (fun _ => 1)
  simp only [one_mul] at hZ
  have hz (i) (hi : i ∈ I) : ‖Z i‖^2 = Stability.average R U := by
    let x := fun j : Stability.Lattice d => if j = i then (1:ℂ) else 0
    have hpush : push I Z x = Z i := by
      simp [push, LinearMap.sum_apply,x,hi,ite_smul]
    have hem : embed I x = Finsupp.single i 1 := by
      ext j
      by_cases hj : j = i
      · subst j
        simp [embed_at x hi,x]
      · have hz' : embed I x j = 0 := by
          change Finsupp.indicator I (fun j _ => x j) j = 0
          simp [Finsupp.indicator_apply,x,hj]
        simp [hz',Ne.symm hj]
    simpa only [hpush,hem,single_diagonal,one_pow,mul_one] using hZ x
  obtain ⟨m,hm,cut,hcut⟩ := gram_cut I Z (dispersion R) hs
  refine ⟨m,hm.trans_eq ?_,cut,fun x hx => ?_⟩
  · rw [mul_assoc,Finset.sum_mul]
    exact congrArg (fun r : ℝ => 8*r) (Finset.sum_congr rfl fun i hi => by rw [hz i hi])
  · rw [potentialForm,← hZ x]
    exact hcut x hx

theorem potential_add (hr : 0 < R) (hu : Potential (cube d R) U M) (u v : Modes d) :
    potentialForm R U (u+v) ≤ 2 * potentialForm R U u + 2 * potentialForm R U v := by
  let T := u.support ∪ v.support
  obtain ⟨n,Z,hZ⟩ := GramFactor.weighted_coordinates T hr zero_le_one hu (fun _ => 1)
  simp only [one_mul] at hZ
  have hem (w : Modes d) (hw : w.support ⊆ T) : embed T w = w := by
    ext i
    by_cases hi : i ∈ T
    · exact embed_at _ hi
    · exact (Finsupp.notMem_support_iff.mp (fun h => hi (support_le w h))).trans
        (Finsupp.notMem_support_iff.mp (fun h => hi (hw h))).symm
  have he := hem u Finset.subset_union_left
  have he' := hem v Finset.subset_union_right
  change potentialForm R U (u+v) ≤ _
  have hz (x) : potentialForm R U (embed T x) = ‖push T Z x‖^2 := (hZ x).symm
  rw [← he,← he',← map_add,hz,hz,hz,map_add]
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (push T Z u) (push T Z v)) 2
  nlinarith only [h,sq_nonneg (‖push T Z u‖ - ‖push T Z v‖)]

theorem embed_partition (T : Finset (Stability.Lattice d)) (P : Stability.Lattice d → Prop)
    [DecidablePred P] (x : Stability.Lattice d → ℂ) :
    embed T x = embed (T.filter P) x + embed (T.filter (fun i => ¬ P i)) x := by
  ext i
  change Finsupp.indicator T (fun j _ => x j) i =
    Finsupp.indicator (T.filter P) (fun j _ => x j) i +
    Finsupp.indicator (T.filter (fun j => ¬ P j)) (fun j _ => x j) i
  by_cases h : P i <;> simp [Finsupp.indicator_apply,h]

theorem form_partition (T : Finset (Stability.Lattice d)) (P : Stability.Lattice d → Prop)
    [DecidablePred P] (x : Stability.Lattice d → ℂ) (s : Stability.Lattice d → ℝ) :
    form T s x = form (T.filter P) s x + form (T.filter (fun i => ¬ P i)) s x :=
  (Finset.sum_filter_add_sum_filter_not _ _ _).symm

theorem outer_cut {U : X (d+1) → ℝ} (hr : 1 ≤ R) (hτ : R⁻¹ ≤ τ)
    (hM : 0 < M) (hu : Potential (cube (d+1) R) U M)
    (I : Finset (Stability.Lattice (d+1)))
    (hi : ∀ p ∈ I, 1 - τ ≤ ‖wave R (tailMode p)‖^2 ∧ τ ≤ dispersion R p) :
    ∃ m : ℕ, (m:ℝ) ≤ 8 * (outerConstant d M * R^(d+1)) * Stability.average R U ∧
      ∃ cut : (Stability.Lattice (d+1) → ℂ) →ₗ[ℂ] Block m, ∀ x, cut x = 0 →
        4 * potentialForm R U (embed I x) ≤ form I (dispersion R) x := by
  have hr' := zero_lt_one.trans_le hr
  have hp := (inv_pos.mpr hr').trans_le hτ
  let P := fun p : Stability.Lattice (d+1) => dispersion R p ≤ 8*M
  let J := I.filter P
  let H := I.filter (fun i => ¬ P i)
  obtain ⟨m,hm,cut,hcut⟩ := potential_cut hr' hu J (fun i h =>
    hp.trans_le (hi i (Finset.mem_filter.mp h).1).2)
  have hsum := outer_sum hr hτ J (M := M) (by
    intro i h
    obtain ⟨hi',h'⟩ := Finset.mem_filter.mp h
    exact ⟨(hi i hi').1,(hi i hi').2,h'⟩)
  refine ⟨m,hm.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum
    (by norm_num)) (mean_nonneg hr' hu)),cut,?_⟩
  intro x hx
  have hh : 8 * potentialForm R U (embed H x) ≤ form H (dispersion R) x := by
    have h := GramFactor.weighted_bound H hr' hM.le hu (fun _ => 1)
      (fun _ => ⟨zero_le_one,le_rfl⟩) x
    refine (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 8)).trans ?_
    rw [← mul_assoc,Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi' => mul_le_mul_of_nonneg_right
      (lt_of_not_ge (Finset.mem_filter.mp hi').2).le (sq_nonneg _)
  rw [embed_partition I P,form_partition I P]
  change 4 * potentialForm R U (embed J x + embed H x) ≤
    form J (dispersion R) x + form H (dispersion R) x
  linarith only [potential_add hr' hu (embed J x) (embed H x),hcut x hx,hh]

/-- Remove the outer modes of dispersion at most τ, then apply the Gram cut. -/
theorem outer_constraints {U : X (d+1) → ℝ} (hr : 1 ≤ R) (hτ : R⁻¹ ≤ τ)
    (ht : τ < 1/4) (hM : 0 < M) (hu : Potential (cube (d+1) R) U M)
    (I : Finset (Stability.Lattice (d+1))) (hi : ∀ p ∈ I, 1 - τ ≤ ‖wave R (tailMode p)‖^2) :
    ∃ m : ℕ, (m:ℝ) ≤ (bandCost (d+1) * τ + 8 * outerConstant d M * Stability.average R U) * R^(d+1) ∧
      ∃ cut : (Stability.Lattice (d+1) → ℂ) →ₗ[ℂ] Block m, ∀ x, cut x = 0 →
        4 * potentialForm R U (embed I x) ≤ form I (dispersion R) x := by
  let P := fun p : Stability.Lattice (d+1) => dispersion R p ≤ τ
  let B := I.filter P
  let J := I.filter (fun p => ¬ P p)
  have hp := (inv_pos.mpr (zero_lt_one.trans_le hr)).trans_le hτ
  have hb := band_card hr B hτ (by
    intro p h
    obtain ⟨hi',hle⟩ := Finset.mem_filter.mp h
    have hl : -τ ≤ dispersion R p := by
      rw [dispersion,wave_sq]
      linarith [hi p hi',sq_nonneg (wave R p 0)]
    have hle' : deviation (wave R p) ≤ τ := abs_le.mpr ⟨hl,hle⟩
    constructor <;> linarith)
  obtain ⟨m,hm,cut,hcut⟩ := outer_cut hr hτ hM hu J (fun p h =>
    ⟨hi p (Finset.mem_filter.mp h).1,(lt_of_not_ge (Finset.mem_filter.mp h).2).le⟩)
  let bad : (Stability.Lattice (d+1) → ℂ) →ₗ[ℂ] Block B.card :=
    LinearMap.pi fun i => LinearMap.proj (B.equivFin.symm i).val
  let c := bad.prod cut
  let e : (Block B.card × Block m) ≃ₗ[ℂ] Block (B.card + m) :=
    LinearEquiv.ofFinrankEq _ _ (by simp [Block,Module.finrank_prod])
  refine ⟨B.card+m,by push_cast; linarith only [hb,hm],e.toLinearMap.comp c,?_⟩
  intro x hx
  have hc : c x = 0 := e.injective (hx.trans (map_zero e).symm)
  have h0 : bad x = 0 := congrArg Prod.fst hc
  have h1 : cut x = 0 := congrArg Prod.snd hc
  have hz (i) (hi' : i ∈ B) : x i = 0 := by
    have h := congrFun h0 (B.equivFin ⟨i,hi'⟩)
    simpa [bad] using h
  have hem : embed B x = 0 := by
    ext i
    by_cases h : i ∈ B
    · exact (embed_at _ h).trans (hz i h)
    · exact Finsupp.notMem_support_iff.mp (fun h' => h (support_le x h'))
  have hform : form B (dispersion R) x = 0 :=
    Finset.sum_eq_zero fun i h => by simp [hz i h]
  rw [embed_partition I P,form_partition I P,hem,hform,zero_add,zero_add]
  exact hcut x h1

end Packing.PhaseCosts
