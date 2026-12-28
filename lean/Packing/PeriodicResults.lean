-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Packing.Final
public import Packing.PeriodicExamples
public import Packing.BallRows

@[expose] public section
namespace Packing.Periodic
open Bornology Set Boxes

variable (ht : PhaseCosts.Realify.RealTransfer) {g : ℝ → ℝ}
    (fk : ∀ d : ℕ, 2 ≤ d → Extraction.StandardFK d g)
    (profile : Extraction.Profile g) (pair : Extraction.Complementary g)
    (phase : ∀ m : ℕ, 2 ≤ m → ∃ T : Hemisphere m, A2 T ∧ StripLocalization T)
    (motion : ∀ m : ℕ, 2 ≤ m → B1 m)

include ht profile pair

/-- Periodic configurations of finitely many representatives, at density in [1/2,2]. The one-free-coordinate restriction and the hypotheses of Theorem 9.1 apply. -/
theorem periodic_all {d : ℕ} (hdim : 2 ≤ d) (hg : Extraction.StandardFK d g) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ {n r m : ℕ} (hd : n+r = d) (b : Basis r)
      {U : Set (X d)} {B : Set (X n)} {P : Fin m → Set (X (n+r))},
      IsOpen U → IsBounded U → U.Nonempty →
      IsOpen B → IsBounded B → B.Nonempty → 1 ≤ r →
      copies (hd.symm ▸ U) (cylinder B r) P →
      ∀ {ρ : ℝ}, ρ = (m : ℝ) * vol U / (covol b * vol B) → ρ ∈ Icc (1/2 : ℝ) 2 →
      ∀ k : ℝ, 0 < k → (r = 1 → ∀ E : ℝ, 0 < E → E ≤ 9*k^2/4 → polyaAt B E) →
      let α := overlap P (periods n b)
      ratio U k ρ ≤ 1 - c * phi d n (gain d (torsionArg U k)) + C * penalty d α ∧
      (∀ e : X d, ‖e‖ = 1 → ratio U k ρ ≤
        1 - c * phi d n (chordGain d (chordArg U k e)) + C * penalty d α) ∧
      ratio U k ρ ≤ 1 - c * heatGain d (relativeLoss U k ρ) + C * penalty d α :=
  periodic_estimates (Packing.Paper.theorem_9_1 hdim ht hg profile pair)

include fk phase motion

/-- The projected-base case of Corollary 9.2 for positive filling, high density and small overlap, with the base condition for one free coordinate. -/
theorem projected_all (m : ℕ) (hm : 2 ≤ m) (v : ℝ) (hv : 0 < v) :
    ∃ c ε : ℝ, 0 < c ∧ 0 < ε ∧
      ∀ {n r : ℕ} (_hd : n+r = m+1) (_hr : 1 ≤ r)
        (F : X (m+1) ≃ᵢ X (n+r)) (b : Basis r) {V : Set (X (m+1))} {s : ℝ},
        Stack V v s →
        1-ε ≤ vol V / (covol b * vol (projection n r (F '' V))) →
        fraction n (F '' V) b ≤ ε →
        (r = 1 → ∀ E : ℝ, 0 < E → polyaAt (projection n r (F '' V)) E) →
        ∀ k : ℝ, 0 < k →
          c * vol V * k^(m+1) / (1+k*s) ≤ L (m+1) * vol V * k^(m+1) - N V (k^2) :=
  projected_bound (Packing.Paper.corollary_9_2 ht fk profile pair phase motion)
    m hm v hv

/-- The final application to stacks of convex sections whose translated boxes are nearly filled. The shortest side controls the gain in dimension at least three. -/
theorem nearly_full (m : ℕ) (hm : 2 ≤ m) :
    ∃ c η : ℝ, 0 < c ∧ 0 < η ∧ η ≤ 1/2 ∧
      ∀ {U : Set (X (m+1))} {b : ℝ}, Stack U (1-η) b →
        ∀ k : ℝ, 0 < k →
          c * vol U * k^(m+1) / (1+k*b) ≤ L (m+1) * vol U * k^(m+1) - N U (k^2) :=
  moving_bound (Packing.Paper.corollary_9_2 ht fk profile pair phase motion)
    m hm

/-- For three-dimensional stacks with one free horizontal axis, the planar ball-section estimate supplies the base bound under the stated density and overlap hypotheses. -/
theorem one_horizontal (hi : PlanarBallBound) (v : ℝ) (hv : 0 < v) :
    ∃ c ε : ℝ, 0 < c ∧ 0 < ε ∧
      ∀ {U : Set (X 3)} {b : ℝ} {A : Frame 2} {D : Sides 2 b}
        {F : X 3 ≃ₗᵢ[ℝ] X 3} (e : Basis 1),
        Layout U v A D → preservesHeight A F →
        1-ε ≤ vol U / (covol e * vol (projection 2 1 (F '' U))) →
        fraction 2 (F '' U) e ≤ ε →
        ∀ k : ℝ, 0 < k →
          c * vol U * k^3 / (1+k*b) ≤ L 3 * vol U * k^3 - N U (k^2) :=
  planar_bound (Packing.Paper.corollary_9_2 ht fk profile pair phase motion)
    (interval_estimate hi) v hv

end Packing.Periodic
