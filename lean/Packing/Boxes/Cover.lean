-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - A uniform count of covering balls and the small empty-list integral.
module
public import Packing.Core
public import Packing.Boxes.Lists

@[expose] public noncomputable section
open MeasureTheory Set Bornology Filter
open scoped Pointwise ENNReal Topology
namespace Packing.Boxes
variable {m : ℕ} {U : Set (X (m+1))} {v b k : ℝ}

variable {D : Sides m b} {T : Hemisphere m} {S : Set (X m)}

/-- Grid at the *shortest* side already suffices for the codimension-two estimate. -/
lemma Fits.cover (h : Fits D S) (hm : 2 ≤ m) :
    ∃ P : Finset (X m), (P.card : ℝ) ≤ 2^m * D.size / b^m ∧
      ∀ x ∈ S, ∃ z ∈ P, dist x z ≤ m*b := by
  classical
  obtain ⟨t, ht⟩ := h
  let n := fun i => ⌊D.side i / b⌋₊ + 1
  let point := fun j : ∀ i, Fin (n i) =>
    (WithLp.toLp 2 (fun i => t i + (j i).val * b) : X m)
  have hb := D.pos
  refine ⟨Finset.univ.image point, ?_, ?_⟩
  · have hcard : (↑(Finset.univ.image point).card : ℝ) ≤ ∏ i, (n i : ℝ) := by
      have h' := Finset.card_image_le (s := Finset.univ) (f := point)
      simpa [Fintype.card_pi, Nat.cast_prod] using (Nat.cast_le (α := ℝ)).mpr h'
    apply hcard.trans
    calc
      _ ≤ ∏ i, 2 * D.side i / b := by
        refine Finset.prod_le_prod₀ (fun i _ => Nat.cast_nonneg (n i)) ?_
        intro i _
        have hi : 1 ≤ D.side i / b := (one_le_div hb).mpr (D.le i)
        simp only [n, Nat.cast_add, Nat.cast_one, mul_div_assoc]
        linarith [Nat.floor_le (zero_le_one.trans hi)]
      _ = _ := by simp [Finset.prod_div_distrib, Finset.prod_mul_distrib, Sides.size]
  · intro x hx
    let a := fun i => (x i - t i) / b
    let j : ∀ i, Fin (n i) := fun i =>
      ⟨⌊a i⌋₊, Nat.lt_succ_of_le (Nat.floor_mono (div_le_div_of_nonneg_right
        (show x i - t i ≤ D.side i by linarith [(ht x hx i).2]) hb.le))⟩
    refine ⟨point j, Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
    have hdist (i) : dist (x i) (point j i) ≤ b := by
      have hai : 0 ≤ a i := div_nonneg (sub_nonneg.mpr (ht x hx i).1) hb.le
      have hl := (le_div_iff₀ hb).mp (Nat.floor_le hai)
      have hu := (div_lt_iff₀ hb).mp (Nat.lt_floor_add_one (a i))
      rw [Real.dist_eq]
      change |x i - (t i + ↑⌊a i⌋₊ * b)| ≤ b
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    apply (sq_le_sq₀ dist_nonneg (by positivity : 0 ≤ (m : ℝ) * b)).mp
    rw [EuclideanSpace.dist_sq_eq]
    calc
      _ ≤ ∑ _i : Fin m, b^2 := Finset.sum_le_sum fun i _ => by
        gcongr
        exact hdist i
      _ = m*b^2 := by simp
      _ ≤ _ := by
        rw [mul_pow]
        have hm' : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
        gcongr
        nlinarith

lemma CoverEstimate.decay (h : CoverEstimate T) (hm : 2 ≤ m) {s : ℝ} (hs : 0 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ {b : ℝ}, 1 ≤ b → ∀ D : Sides m b, ∀ S, Usable S → Fits D S →
      T.T S s / D.H ≤ C/b := by
  obtain ⟨C,hC,hcov⟩ := h s hs
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  refine ⟨C*2^m*(m:ℝ)^(m-2), by positivity, ?_⟩
  intro b hb D S hu hf
  obtain ⟨P,hP,hp⟩ := hf.cover hm
  have hb' := D.pos
  have hsize := D.size_pos
  apply (div_le_iff₀ D.H_pos).mpr
  calc
    _ ≤ C * P.card * ((m:ℝ)*b)^(m-2) := hcov S hu _ (one_le_mul_of_one_le_of_one_le hm' hb) P hp
    _ ≤ C * (2^m * D.size / b^m) * ((m:ℝ)*b)^(m-2) := by gcongr
    _ = _ := by
      have hpow : b^m = b^(m-2)*b^2 := by rw [← pow_add, Nat.sub_add_cancel hm]
      rw [hpow, mul_pow, Sides.H]
      field_simp

def UnitTube (m : ℕ) : Prop :=
  ∃ M : ℝ, 0 < M ∧ ∀ {b : ℝ}, 1 ≤ b → ∀ D : Sides m b, ∀ S, Usable S → Fits D S →
    vol (tube S 1) ≤ M * D.H

/-- The uniform little-oh argument. A violating sequence would contradict dominated
convergence after division by its own transverse area, even with unbounded aspect ratios. -/
lemma uniform_cost (hm : 2 ≤ m) (hT : CoverEstimate T) (ht : UnitTube m)
    {η : ℝ} (he : 0 < η) : ∃ K : ℝ, ∀ {b : ℝ}, K ≤ b → ∀ D : Sides m b, SmallCost T D η := by
  obtain ⟨M,hM,hM'⟩ := ht
  obtain ⟨g,hg,hg'⟩ := T.majorant
  by_contra! h
  unfold SmallCost at h
  push Not at h
  choose b hb D S hu hf hc using fun n : ℕ => h ((n : ℝ)+1)
  have hb' (n : ℕ) : 1 ≤ b n := le_trans (by simp) (hb n)
  let F := fun (n : ℕ) (s : ℝ) => T.T (S n) s / (D n).H
  have hi (n) : IntegrableOn (F n) (Ioc 0 2) := (T.integ _ (hu n)).div_const _
  have hdom (n) : ∀ᵐ s ∂volume.restrict (Ioc (0:ℝ) 2), ‖F n s‖ ≤ |g s| * M := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hn := T.nonneg _ (hu n) s hs.1
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hn (D n).H_pos.le)]
    apply (div_le_iff₀ (D n).H_pos).mpr
    apply (hg' _ (hu n) s hs.1).trans
    rw [mul_assoc]
    exact mul_le_mul (le_abs_self _) (hM' (hb' n) _ _ (hu n) (hf n))
      ENNReal.toReal_nonneg (abs_nonneg _)
  have hbtop : Tendsto b atTop atTop := tendsto_atTop_mono
    (fun n => le_trans (le_add_of_nonneg_right zero_le_one) (hb n)) tendsto_natCast_atTop_atTop
  have hz : ∀ᵐ s ∂volume.restrict (Ioc (0:ℝ) 2), Tendsto (fun n => F n s) atTop (𝓝 0) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    obtain ⟨C,_,hC⟩ := hT.decay hm hs.1
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_const_nhds.div_atTop hbtop (a := C))
      (fun n => div_nonneg (T.nonneg _ (hu n) _ hs.1) (D n).H_pos.le)
      (fun n => hC (hb' n) _ _ (hu n) (hf n))
  have hh := tendsto_integral_of_dominated_convergence (μ := volume.restrict (Ioc 0 2))
    (F := F) (f := fun _ => (0:ℝ)) _ (fun n => (hi n).aestronglyMeasurable)
    (hg.abs.mul_const M) hdom hz
  rw [integral_zero] at hh
  obtain ⟨n,hn⟩ := (hh.eventually (gt_mem_nhds he)).exists
  dsimp only [F] at hn
  rw [integral_div, div_lt_iff₀ (D n).H_pos] at hn
  exact (not_lt_of_ge hn.le) (hc n)

end Packing.Boxes
