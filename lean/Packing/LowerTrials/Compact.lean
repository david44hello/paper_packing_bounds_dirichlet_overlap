-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Prove compactness of the mass embedding and closedness of the Dirichlet constraint.
module
public import Packing.Core
public import Packing.LowerTrials.Graph
public import Packing.LowerTrials.Synthesis

@[expose] public noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace Packing.LowerTrials
open Filler
variable {d n K J a : ℕ} {R t γ b A C : ℝ} {Z : Cell d}

open Filter Topology
variable {F : ℕ → Coeff d} {u : Coeff d}

def Point (F : ℕ → Coeff d) (u : Coeff d) : Prop :=
  ∀ p, Tendsto (fun i => F i p) atTop (𝓝 (u p))

theorem lower_norm (h : Point F u) {b : ℕ → ℝ} {L : ℝ}
    (hb : ∀ n, ‖F n‖ ^ 2 ≤ b n) (hl : Tendsto b atTop (𝓝 L)) :
    ‖u‖ ^ 2 ≤ L := by
  apply le_of_forall_pos_le_add
  intro ε hε
  have he : ∀ᶠ n in atTop, ‖F n‖ ^ 2 ≤ L+ε :=
    (hl.eventually (gt_mem_nhds (lt_add_of_pos_right L hε))).mono fun i hi => (hb i).trans hi.le
  have hx : 0 ≤ L+ε := by
    obtain ⟨i,hi⟩ := he.exists
    exact (sq_nonneg _).trans hi
  have ht := lp.norm_le_of_tendsto (F := F) (f := u)
    (he.mono fun _ hi => Real.le_sqrt_of_sq_le hi) (tendsto_pi_nhds.mpr h)
  exact (pow_le_pow_left₀ (norm_nonneg _) ht 2).trans_eq (Real.sq_sqrt hx)

/-- Coordinate compactness for a bounded sequence of finite lists. -/
theorem extract (V : ℕ → Fin J → Coeff d) (h : ∀ k j, ‖V k j‖ ≤ C) :
    ∃ (w : Fin J → Coeff d) (φ : ℕ → ℕ), StrictMono φ ∧
      ∀ j, Point (fun k => V (φ k) j) (w j) := by
  let Y := Fin J → Lattice d → ℂ
  let s : Set Y := {w | ∀ j p, w j p ∈ Metric.closedBall (0 : ℂ) C}
  have hc : IsCompact s :=
    isCompact_pi_infinite fun _ => isCompact_pi_infinite fun _ => isCompact_closedBall _ _
  let g : ℕ → Y := fun k j p => V k j p
  have hg (k) : g k ∈ s := by
    intro j p
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (lp.norm_apply_le_norm (by simp : (2:ℝ≥0∞) ≠ 0) (V k j) p).trans (h k j)
  obtain ⟨w,_,φ,hφ,hw⟩ := hc.tendsto_subseq hg
  have hs (j) : Memℓp (w j) 2 := by
    apply lp.memℓp_of_tendsto (F := fun k => V (φ k) j) _ (tendsto_pi_nhds.mp hw j)
    apply (Metric.isBounded_closedBall (x := (0 : Coeff d)) (r := C)).subset
    rintro _ ⟨i,rfl⟩
    rw [Metric.mem_closedBall,dist_zero_right]
    exact h _ _
  exact ⟨fun j => ⟨w j,hs j⟩,φ,hφ,fun j p =>
    tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hw j) p⟩

/-- Fixed finite projections converge in norm. -/
theorem Point.cut_limit (h : Point F u) (I : Finset (Lattice d)) :
    Tendsto (fun i => LowerTrials.cut I (F i)) atTop (𝓝 (LowerTrials.cut I u)) := by
  simp_rw [cut_sum]
  refine tendsto_finsetSum _ fun p _ => ?_
  exact ((lp.singleContinuousLinearMap ℂ (fun _ : Lattice d => ℂ) 2 (index I p)).continuous.tendsto _).comp
    (h (index I p))

theorem approx (δ : ℝ) (hδ : 0 < δ) (hR : 0 < R) :
    ∃ I : Finset (Lattice d), ∀ v : Coeff d, ‖down R v - down R (cut I v)‖ ≤ δ * ‖v‖ := by
  let I := (finite_window (d := d) hR (δ⁻¹ ^ 2)).toFinset
  refine ⟨I,fun v => ?_⟩
  have he (p : Lattice d) : ‖(down R v - down R (cut I v)) p‖ ^ 2 ≤ δ^2 * ‖v p‖ ^ 2 := by
    by_cases hp : p ∈ I
    · simp only [FunLike.coe_sub, Pi.sub_apply, down_at, cut_at, ite_eq_left hp, sub_self,
        norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      positivity
    have hs : δ⁻¹ ^ 2 < ‖frequency R p‖ ^ 2 :=
      lt_of_not_ge (fun h => hp (Set.Finite.mem_toFinset _ |>.mpr h))
    have hw : 1 ≤ δ^2 * (1 + ‖frequency R p‖ ^ 2) := by
      rw [inv_pow, inv_eq_one_div, div_lt_iff₀ (by positivity)] at hs
      nlinarith
    have hz : down R (cut I v) p = 0 := by simp [down_at,hp]
    rw [FunLike.coe_sub, Pi.sub_apply,hz,sub_zero,← up_sq R v p,← mul_assoc]
    exact le_mul_of_one_le_left (sq_nonneg _) hw
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  exact hasSum_le he (parseval _) ((parseval v).mul_left _)

theorem Point.strong (h : Point F u) (hR : 0 < R) (hb : ∀ i, ‖F i‖ ≤ C) :
    Tendsto (fun i => down R (F i)) atTop (𝓝 (down R u)) := by
  have hC := (norm_nonneg _).trans (hb 0)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := ε / (2 * (C + ‖u‖ + 1))
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨I,hI⟩ := approx (d := d) δ hδ hR
  have ht := ((down_cont R).tendsto _).comp (h.cut_limit I)
  filter_upwards [Metric.tendsto_nhds.mp ht _ (half_pos hε)] with i hi
  have h1 := (hI (F i)).trans (mul_le_mul_of_nonneg_left (hb i) hδ.le)
  have h2 := hI u
  have hh : δ * (2 * (C + ‖u‖ + 1)) = ε := div_mul_cancel₀ _ (by positivity)
  change dist (down R (cut I (F i))) (down R (cut I u)) < ε / 2 at hi
  rw [← dist_eq_norm] at h1 h2
  linarith only [h1,h2,hi,hδ,hh,
    dist_triangle (down R (F i)) (down R (cut I (F i))) (down R u),
    dist_triangle (down R (cut I (F i))) (down R (cut I u)) (down R u),
    dist_comm (down R u) (down R (cut I u))]


theorem Point.closed (h : Point F u) (hb : ∀ i, ‖F i‖ ≤ C)
    {S : Submodule ℂ (Coeff d)} (hs : ∀ i, F i ∈ S) : u ∈ S.topologicalClosure := by
  rw [← S.orthogonal_orthogonal_eq_closure, Submodule.mem_orthogonal]
  intro w hw
  have hc := (norm_nonneg _).trans (hb 0)
  have orth (i : ℕ) : ⟪w,F i⟫_ℂ = 0 := (S.mem_orthogonal' _).mp hw _ (hs i)
  have hcut (s : Finset (Lattice d)) :
      ‖⟪∑ p ∈ s, lp.single 2 p (w p), u⟫_ℂ‖ ≤
        ‖(∑ p ∈ s, lp.single 2 p (w p) : Coeff d) - w‖ * C := by
    let y : Coeff d := ∑ p ∈ s, lp.single 2 p (w p)
    have ht : Tendsto (fun i => ⟪y,F i⟫_ℂ) atTop (𝓝 ⟪y,u⟫_ℂ) := by
      simp only [y, sum_inner, lp.inner_single_left]
      refine tendsto_finsetSum _ fun p _ => ?_
      exact tendsto_const_nhds.inner (h p)
    apply le_of_tendsto ht.norm
    filter_upwards with i
    have he := norm_inner_le_norm (𝕜 := ℂ) (y-w) (F i)
    rw [inner_sub_left,orth,sub_zero] at he
    exact he.trans (mul_le_mul_of_nonneg_left (hb i) (norm_nonneg _))
  have ht := lp.hasSum_single (by simp : (2 : ℝ≥0∞) ≠ ∞) w
  rw [HasSum] at ht
  have hle := le_of_tendsto_of_tendsto'
    (ht.inner (𝕜 := ℂ) (tendsto_const_nhds (x := u))).norm
    ((ht.sub (tendsto_const_nhds (x := w))).norm.mul_const C) hcut
  simpa using hle

end Packing.LowerTrials
