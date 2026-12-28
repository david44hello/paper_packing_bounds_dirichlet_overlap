-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Compact smooth cutoffs with controlled derivatives and clearance at the original cubes.
module
public import Packing.Core
public import Packing.Exterior.Approx
public import Packing.Exterior.Partition

@[expose] public noncomputable section
open MeasureTheory Set Metric Filter Topology
open scoped ContDiff ENNReal
namespace Packing.Exterior
open Stability
open scoped NNReal
variable {d : ℕ} {C Q S : Set (X d)} {b : ℝ} {g : X d → ℝ}

def high : ContDiffBump (1 : ℝ) := ⟨5/12, 7/12, by norm_num, by norm_num⟩
def low : ContDiffBump (0 : ℝ) := ⟨1/8, 1/4, by norm_num, by norm_num⟩

def bumpLip {r : ℝ} (h : ContDiffBump r) : ℝ≥0 :=
  Classical.choose (ContDiff.lipschitzWith_of_hasCompactSupport h.hasCompactSupport
    (show ContDiff ℝ ∞ h from h.contDiff) (by simp))

theorem bump_lip {r : ℝ} (h : ContDiffBump r) : LipschitzWith (bumpLip h) h :=
  Classical.choose_spec (ContDiff.lipschitzWith_of_hasCompactSupport h.hasCompactSupport
    (show ContDiff ℝ ∞ h from h.contDiff) (by simp))

def edge (C : Set (X d)) (b : ℝ) := smooth (thickening (b/2) C) b

theorem edge_eq (hp : 0 < b) {x : X d} (hx : x ∈ closure C) :
    edge C b =ᶠ[𝓝 x] 1 := by
  have h : x ∈ thickening (b/4) C := closure_subset_thickening (by positivity) C hx
  filter_upwards [isOpen_thickening.mem_nhds h] with y hy
  refine smooth_const _ hp fun z hz => indicator_of_mem ?_ _
  obtain ⟨u, hu, hdist⟩ := mem_thickening_iff.mp hy
  exact mem_thickening_iff.mpr ⟨u,hu, by linarith [dist_triangle z y u, mem_ball.mp hz]⟩

theorem edge_sub (hp : 0 < b) (hd : thickening b C ⊆ Q) :
    tsupport (edge C b) ⊆ Q := by
  have hs : Function.support (edge C b) ⊆ thickening (b/8+b/2) C :=
    (smooth_support _ hp).trans (thickening_thickening_subset _ _ _)
  exact (closure_mono hs).trans ((closure_thickening_subset_cthickening _ _).trans
    ((cthickening_subset_thickening' hp (by linarith) C).trans hd))

def localCut (C : Set (X d)) (g : X d → ℝ) (b a : ℝ) {r : ℝ} (h : ContDiffBump r) :=
  fun x => a * (edge C b x * h (g x))

def angle (C : Set (X d)) (g : X d → ℝ) (b : ℝ) := localCut C g b (Real.pi/2) high
def test (C : Set (X d)) (g : X d → ℝ) (b : ℝ) := localCut C g b 1 low

theorem cut_diff (hc : Bornology.IsBounded C) (hp : 0 < b) (hg : ContDiff ℝ ∞ g)
    (a : ℝ) {r : ℝ} (h : ContDiffBump r) : ContDiff ℝ ∞ (localCut C g b a h) :=
  contDiff_const.mul ((smooth_diff isOpen_thickening hc.thickening hp).mul (h.contDiff.comp hg))

theorem cut_sub (hp : 0 < b) (hd : thickening b C ⊆ Q) (a : ℝ) {r : ℝ} (h : ContDiffBump r) :
    tsupport (localCut C g b a h) ⊆ Q :=
  (show tsupport (localCut C g b a h) ⊆ tsupport (edge C b) from
    (tsupport_mul_subset_right (f := fun _ => a) (g := edge C b * (⇑h ∘ g))).trans
      tsupport_mul_subset_left).trans (edge_sub hp hd)

theorem cut_const (hp : 0 < b) {x : X d} (hx : x ∈ closure C)
    (hg : Continuous g) (a : ℝ) {r : ℝ} (h : ContDiffBump r)
    (hi : g x ∈ ball r h.rIn) :
    localCut C g b a h =ᶠ[𝓝 x] fun _ => a := by
  filter_upwards [edge_eq hp hx, (h.eventuallyEq_one_of_mem_ball hi).comp_tendsto
    (hg.tendsto x)] with y hy he
  change h (g y) = 1 at he
  simp [localCut,hy,he]

theorem cut_zero {x : X d} (hg : Continuous g) (a : ℝ) {r : ℝ} (h : ContDiffBump r)
    (hi : h.rOut < dist (g x) r) :
    localCut C g b a h =ᶠ[𝓝 x] 0 := by
  filter_upwards [((hg.dist continuous_const).continuousAt (x := x)).eventually
    (lt_mem_nhds hi)] with y hy
  have h' : h.rOut < dist (g y) r := hy
  simp [localCut,h.zero_of_le_dist h'.le]

def cutSize (d : ℕ) (a : ℝ) {r : ℝ} (h : ContDiffBump r) :=
  (|a| * (slope d + bumpLip h * slope d)) ^ 2

theorem cut_size (hc : Bornology.IsBounded C) (hp : 0 < b)
    (hl : ∀ x y, |g x - g y| * b ≤ slope d * dist x y)
    (a : ℝ) {r : ℝ} (h : ContDiffBump r) (x : X d) :
    gradSq (localCut C g b a h) x ≤ cutSize d a h / b^2 := by
  let k := |a| * (slope d + bumpLip h * slope d)
  have hn : 0 ≤ k := by have := slope_nn d; unfold k; positivity
  have hlip : LipschitzWith ⟨k / b, div_nonneg hn hp.le⟩ (localCut C g b a h) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq]
    change |a * (edge C b x * h (g x)) - a * (edge C b y * h (g y))| ≤ k / b * dist x y
    have h₁ : |edge C b x - edge C b y| * b ≤ slope d * dist x y :=
      smooth_lip isOpen_thickening hc.thickening hp x y
    have h₂ : |h (g x) - h (g y)| * b ≤ bumpLip h * (slope d * dist x y) := by
      have he := (bump_lip h).dist_le_mul (g x) (g y)
      rw [Real.dist_eq,Real.dist_eq] at he
      exact (mul_le_mul_of_nonneg_right he hp.le).trans (by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hl _ _) (by positivity))
    have hn' : edge C b y ∈ Icc (0 : ℝ) 1 := smooth_mem isOpen_thickening hp y
    have h₃ : |edge C b x * h (g x) - edge C b y * h (g y)| ≤
        |edge C b x - edge C b y| + |h (g x) - h (g y)| := by
      rw [show edge C b x * h (g x) - edge C b y * h (g y) =
        (edge C b x - edge C b y) * h (g x) + edge C b y * (h (g x) - h (g y)) by ring]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul,abs_of_nonneg h.nonneg]
        exact mul_le_of_le_one_right (abs_nonneg _) h.le_one
      · rw [abs_mul,abs_of_nonneg hn'.1]
        exact mul_le_of_le_one_left (abs_nonneg _) hn'.2
    rw [← mul_sub, abs_mul, div_mul_eq_mul_div, le_div_iff₀ hp, mul_assoc]
    have hv := add_le_add h₁ h₂
    rw [← add_mul] at hv
    refine (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right h₃ hp.le).trans hv)
      (abs_nonneg a)).trans_eq ?_
    unfold k
    ring
  have he : ‖fderiv ℝ (localCut C g b a h) x‖ ≤ k / b := norm_fderiv_le_of_lipschitz ℝ hlip
  change Geometry.grad _ _ ≤ k ^ 2 / b ^ 2
  rw [← Geometry.norm_grad, ← div_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) he _

end Packing.Exterior
