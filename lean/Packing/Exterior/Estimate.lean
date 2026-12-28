-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Sum the local gradient, volume and variational charges with uniform dimensional constants.
module
public import Packing.Core
public import Packing.Exterior.Cubes

@[expose] public noncomputable section
open MeasureTheory Set Metric Filter Topology
open scoped ContDiff ENNReal
namespace Packing.Exterior
open Stability
open Filler
variable {d n : ℕ} {S F : Set (X d)} {K b M : ℝ} {C Q : Fin n → Set (X d)}
  {U : X d → ℝ}

def angles (S : Set (X d)) (C : Fin n → Set (X d)) (b : ℝ) :=
  fun i => angle (C i) (smooth S b) b

def A (S : Set (X d)) (C : Fin n → Set (X d)) (b : ℝ) :=
  penalty (angles S C b) Finset.univ

def topCost (d : ℕ) (K : ℝ) := K * angleSize d
def sumCost (d : ℕ) (K : ℝ) := 33 * K * angleSize d
def fillCost (d : ℕ) (K : ℝ) := (1 + fillSize d) * (33 * K)
def countCost (d : ℕ) (K M : ℝ) := heatConstant d (M + topCost d K) * (K + 32)

theorem heat_nn (d : ℕ) (M : ℝ) : 0 ≤ heatConstant d M := by unfold heatConstant; positivity
theorem top_nn (d : ℕ) (hk : 1 ≤ K) : 0 ≤ topCost d K :=
  mul_nonneg (zero_le_one.trans hk) (angleSize_nn d)
theorem sum_nn (d : ℕ) (hk : 1 ≤ K) : 0 ≤ sumCost d K :=
  mul_nonneg (mul_nonneg (by norm_num) (zero_le_one.trans hk)) (angleSize_nn d)

theorem Cubes.fill (h : Cubes S K b C Q) (ho : IsOpen S)
    (hb : Bornology.IsBounded S) (hp : 1 ≤ b) (hk : 1 ≤ K) :
    (∑ i, |vol (Q i \ S) - vol (filler (Q i) (smooth S b))|) +
      (∑ i, loss (filler (Q i) (smooth S b))) ≤ fillCost d K * b * loss S := by
  have bp : 0 < b := by linarith
  rw [← Finset.sum_add_distrib]
  have hc (i) := filler_charge (h.core i) (h.op i) ho (h.bounded i) (h.depth i) hp
    (smooth_diff ho hb bp) (smooth_mem ho bp) (smooth_lip ho hb bp)
  have hh (i) := add_le_add (vol_filler (S := S) (C := C i) (g := smooth S b) (h.bounded i)) (hc i)
  refine (Finset.sum_le_sum fun i _ => (hh i).trans_eq (show _ =
    (1 + fillSize d) * vol (layer S (C i) (Q i) (smooth S b)) by ring)).trans ?_
  rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (layer_sum h ho hb hp hk)
    (add_nonneg zero_le_one (fillSize_pos d).le)).trans_eq (by unfold fillCost; ring)

theorem Cubes.angle_diff (h : Cubes S K b C Q) (ho : IsOpen S)
    (hb : Bornology.IsBounded S) (hp : 0 < b) (i) :
    ContDiff ℝ ∞ (angles S C b i) :=
  cut_diff ((h.bounded i).subset (h.subset i)) hp (smooth_diff ho hb hp) _ high

theorem Cubes.bound (h : Cubes S K b C Q) (ho : IsOpen S) (hb : Bornology.IsBounded S)
    (hp : 0 < b) (x : X d) : A S C b x ≤ topCost d K / b^2 := by
  have hn := div_nonneg (angleSize_nn d) (sq_nonneg b)
  have hv := mul_le_mul_of_nonneg_right (h.mult hp (fun _ => Subset.rfl) x) hn
  rw [Finset.sum_mul, ← mul_div_assoc] at hv
  unfold A penalty angles
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) hv
  by_cases hx : x ∈ Q i
  · rw [indicator_of_mem hx, one_mul]
    exact cut_size ((h.bounded i).subset (h.subset i)) hp (smooth_lip ho hb hp) _ high x
  · rw [indicator_of_notMem hx, zero_mul]
    exact (grad_off (cut_sub (g := smooth S b) hp (h.depth i) (Real.pi/2) high) hx).le

theorem Cubes.integral (h : Cubes S K b C Q) (ho : IsOpen S)
    (hb : Bornology.IsBounded S) (hp : 1 ≤ b) (hk : 1 ≤ K) :
    Integrable (A S C b) ∧ (∫ x, A S C b x) ≤ sumCost d K * loss S / b := by
  have bp : 0 < b := by linarith
  have hi (i) := angle_charge (h.core i) (h.op i) ho (h.bounded i) (h.depth i) bp
    (smooth_diff ho hb bp) (smooth_mem ho bp) (smooth_lip ho hb bp)
  unfold A penalty angles
  refine ⟨integrable_finsetSum Finset.univ (fun i _ => (hi i).1), ?_⟩
  rw [integral_finsetSum _ (fun i _ => (hi i).1)]
  refine (Finset.sum_le_sum fun i _ => (hi i).2).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (layer_sum h ho hb hp hk)
    (div_nonneg (angleSize_nn d) (sq_nonneg b))).trans_eq ?_
  unfold sumCost
  field_simp

theorem Cubes.support (h : Cubes S K b C Q) (ho : IsOpen S)
    (hb : Bornology.IsBounded S) (hp : 0 < b) (x : X d) (hx : A S C b x ≠ 0) :
    ball x (b/4) ⊆ collar C Q b ∨ smooth S b x ∈ Icc (1/3) (2/3) := by
  by_cases hm : smooth S b x ∈ Icc (1/3) (2/3)
  · exact Or.inr hm
  obtain ⟨i,hi⟩ : ∃ i, gradSq (angles S C b i) x ≠ 0 := by
    by_contra! hs
    apply hx
    unfold A penalty
    exact Finset.sum_eq_zero fun i _ => hs i
  have hs := angle_support hp (h.depth i) (smooth_diff ho hb hp).continuous
    (fun y => (smooth_mem ho hp y).2) hi
  exact Or.inl fun y hy => mem_iUnion.mpr ⟨i,
    mem_thickening_iff.mpr ⟨x,hs.2.resolve_right hm,hy⟩⟩

theorem Cubes.keep (h : Cubes S K b C Q) (hd : 1 ≤ d) (he : Enclosed F S)
    (hp : 1 ≤ b) (hk : 1 ≤ K) (hm : 0 ≤ M) (hu : Potential F U M) :
    potentialCount F 1 U ≤
      (∑ i, potentialCount (kept F (Q i) (smooth S b)) 1 (U + A S C b)) +
        countCost d K M * b * loss S := by
  have bp : 0 < b := by linarith
  have hc := (smooth_diff he.outer he.bounded bp).continuous
  have ha (x) : A S C b x ≤ topCost d K :=
    (h.bound he.outer he.bounded bp x).trans (div_le_self (top_nn d hk) (one_le_pow₀ hp))
  refine (ims_family hd he.inner he.inner_bounded (fun i => open_kept he.inner (h.op i) hc)
    (fun i x hx => hx.1.1) (fun i => open_outside (C i) hc)
    (h.angle_diff he.outer he.bounded bp) (fun i => keep_sub bp (h.depth i) hc)
    (fun i => outside_sub bp (C i) hc (fun x => (smooth_mem he.outer bp x).2)) hu
    (add_nonneg hm (top_nn d hk)) ha).trans ?_
  exact add_le_add_right ((mul_le_mul_of_nonneg_left (outside_vol h he.outer he.bounded hp he.sub)
    (heat_nn d _)).trans_eq (by unfold countCost; ring)) _

end Packing.Exterior
