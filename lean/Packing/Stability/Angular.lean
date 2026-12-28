-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Section 3. Reduction of angular lattice counts to Euclidean shell volume.
module
public import Packing.Stability.Far

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal Asymptotics
namespace Packing.Stability
open Classical
variable {d : ℕ} {F S : Set (X d)} {M : ℝ} {U : X d → ℝ}

namespace Dyadic
open Radial Metric
variable {R b u v A : ℝ} {k r : ℕ}

def thickIntersection (y : X d) (u v : ℝ) : Set (X d) :=
  {x | deviation x < 3*u ∧ deviation (x-y) < 3*v}

/-- The continuous angular estimate in the proof of §2, applied to two widths.
The squared displacement factor removes the small-displacement singularity. -/
def ShellVolume (d : ℕ) (A : ℝ) : Prop :=
  ∀ y : X d, ∀ u ∈ Ioo (0:ℝ) 1, ∀ v ∈ Ioo (0:ℝ) 1,
    ‖y‖^2 * vol (thickIntersection y u v) ≤
      A * unitVol d * intersectionCost d u v

private theorem expand {x p : X d} (hu : u ∈ Ioo (0 : ℝ) 1) (hp : deviation p < 2*u)
    (h : dist x p < u/5) : deviation x < 3*u := by
  have hp' : ‖p‖^2 - 1 < 2*u := (abs_lt.mp hp).2
  have hp2 : ‖p‖ < 2 := by nlinarith [hu.2, norm_nonneg p]
  have hx : |‖x‖ - ‖p‖| < u/5 :=
    (abs_norm_sub_norm_le x p).trans_lt (by simpa [dist_eq_norm] using h)
  have hsum : ‖x‖ + ‖p‖ ≤ 5 := by linarith [(abs_lt.mp hx).2,hu.2]
  have hdiff : |‖x‖^2 - ‖p‖^2| ≤ u := by
    rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact (mul_le_mul hsum hx.le (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  unfold deviation at *
  linarith only [hp,hdiff,abs_sub_le (‖x‖^2) (‖p‖^2) 1]

theorem angular_of_volume (h : ShellVolume d A) (hb : b ∈ Ioo (0 : ℝ) (1/8))
    (hr : 0 < R) (hR : R⁻¹ ≤ b/5) : Angular d A R b := by
  intro k r p s hp hs _ _ ξ T i j hi hj
  let U := intersections p s R b T i j
  let P : Pairs k r → Lattice d := fun a => p a.1
  let y := wave R ξ
  let u := width b i
  let v := width b j
  let S := thickIntersection y u v
  have bu : b ≤ u := le_mul_of_one_le_right hb.1.le (one_le_pow₀ (by norm_num))
  have bv : b ≤ v := le_mul_of_one_le_right hb.1.le (one_le_pow₀ (by norm_num))
  have hu : u ∈ Ioo (0:ℝ) 1 := ⟨hb.1.trans_le bu,hi⟩
  have hv : v ∈ Ioo (0:ℝ) 1 := ⟨hb.1.trans_le bv,hj⟩
  have he (a) (ha : a ∈ U) : p a.1 - s a.2 = ξ :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
  have hpj : Set.InjOn P U := by
    intro a ha a' ha' h'
    have hf := (he a ha).trans (he a' ha').symm
    change p a.1 = p a'.1 at h'
    rw [h'] at hf
    exact Prod.ext (hp h') (hs (sub_right_inj.mp hf))
  have hbs : Bornology.IsBounded S := by
    apply (isBounded_ball (x := (0 : X d)) (r := 3)).subset
    intro x hx
    rw [mem_ball,dist_zero_right]
    have hh : ‖x‖^2 - 1 < 3*u := (abs_lt.mp hx.1).2
    nlinarith [hu.2,norm_nonneg x]
  have hsub (z) (hz : z ∈ U.image P) : ball (wave R z) R⁻¹ ⊆ S := by
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨_,h1,h2⟩ := Finset.mem_filter.mp ha
    intro x hx
    have hd : dist x (wave R (p a.1)) < b/5 := (mem_ball.mp hx).trans_le hR
    have hshift : wave R (p a.1) - y = wave R (s a.2) := by
      unfold y
      rw [← he a ha]
      ext e
      simp [wave]
      ring
    refine ⟨expand hu h1.2 (hd.trans_le (by linarith)), expand hv h2.2 ?_⟩
    rw [← hshift,dist_sub_right]
    exact hd.trans_le (by linarith)
  have hc := cover_card hr (U.image P) S hbs hsub
  rw [Finset.card_image_of_injOn hpj] at hc
  have heq : (∑ a ∈ U, ‖wave R (p a.1 - s a.2)‖^2) = U.card * ‖y‖^2 := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun a ha => by rw [he a ha]
  rw [heq]
  apply le_of_mul_le_mul_right _ (unitVol_pos d)
  have hvol : ‖y‖^2 * vol S ≤ A * unitVol d * intersectionCost d u v := h y u hu v hv
  change (U.card : ℝ) * ‖y‖^2 * unitVol d ≤ A * R^d * intersectionCost d u v * unitVol d
  linarith only [mul_le_mul_of_nonneg_right hc (sq_nonneg ‖y‖),
    mul_le_mul_of_nonneg_right hvol (pow_nonneg hr.le d)]

end Dyadic
end Packing.Stability
