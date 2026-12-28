-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Recover the original mass and bound the two squared approximation errors on a finite band.
module
public import Packing.Core
public import Packing.Filler.Width

@[expose] public noncomputable section
open MeasureTheory Set
namespace Packing.Filler

/-- For a unit vector, μ denotes the shifted energy divided by t, f is the
*squared* mass on U, and tail and shell are norms of u off E and of f on E.
The last three quantities are norms divided by the square root of tμ. -/
structure State where
  μ : ℝ
  f : ℝ
  tail : ℝ
  shell : ℝ
  potential : ℝ
  radial : ℝ
  remainder : ℝ

/-- Inputs to the recovery argument. The tail estimate is for width 64t/γ².
In particular the split uses the lower cutoff on the G component only. -/
structure Valid (γ : ℝ) (s : State) : Prop where
  positive : 0 < s.μ
  mass : s.f ≤ 1
  split : s.μ + (1 + γ) * (1 - s.f) ≤ s.potential ^ 2 * s.μ + (1 + γ / 4)
  outside : 64 * s.tail ^ 2 ≤ γ ^ 2 * s.μ
  pairing : s.f ≤ s.shell + s.tail
  pot : 0 ≤ s.potential
  triangle : s.potential ≤ 1 / 8 + s.radial + s.remainder

variable {γ t H b C : ℝ} {s : State} {K J : ℕ}

theorem recover (hg : 0 < γ) (hg' : γ < 1 / 4) (hs : Valid γ s)
    (ha : s.potential ^ 2 ≤ 1 / 2) :
    γ / 2 ≤ s.f ∧ s.μ ≤ 3 ∧ γ ^ 2 / 16 ≤ s.shell ^ 2 := by
  have h := (hs.split.trans (add_le_add_left
    (mul_le_mul_of_nonneg_right ha hs.positive.le) _))
  have hμ : s.μ ≤ 3 := by
    linarith [mul_nonneg (show 0 ≤ 1 + γ by linarith) (sub_nonneg.mpr hs.mass)]
  have hf : γ / 2 ≤ s.f := by
    by_contra! hn
    have hh := mul_lt_mul_of_pos_left hn (show 0 < 1 + γ by linarith)
    nlinarith [hs.positive, mul_pos hg (sub_pos.mpr hg')]
  refine ⟨hf, hμ, ?_⟩
  have hq : s.tail ≤ γ / 4 := by
    have hh := hs.outside.trans (mul_le_mul_of_nonneg_left hμ (sq_nonneg _))
    by_contra! hn
    nlinarith [sq_nonneg (s.tail - γ / 4), mul_lt_mul_of_pos_left hn hg]
  have hr : γ / 4 ≤ s.shell := by linarith [hs.pairing]
  nlinarith [sq_le_sq₀ (by positivity : 0 ≤ γ / 4)
    ((show 0 ≤ γ / 4 by positivity).trans hr) |>.mpr hr]

def State.error (s : State) := s.radial ^ 2 + s.remainder ^ 2
def State.output (s : State) := s.shell ^ 2 / s.μ

/-- Diagonalize the shifted form in the trial space before applying the trace bounds.
This counts bad vectors directly, without choosing separate exceptional subspaces. -/
theorem state_cost (hg : 0 < γ) (hg' : γ < 1 / 4) (hs : Valid γ s) :
    1 ≤ 16 * s.error + 48 / γ ^ 2 * s.output := by
  by_cases ha : s.potential ^ 2 ≤ 1 / 2
  · obtain ⟨_, hμ, hr⟩ := recover hg hg' hs ha
    refine le_add_of_nonneg_of_le (by unfold State.error; positivity) ?_
    unfold State.output
    have hp := hs.positive
    rw [div_mul_div_comm, le_div_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left hμ (sq_nonneg γ)]
  · have hp := hs.positive
    refine le_add_of_le_of_nonneg ?_ (by unfold State.output; positivity)
    have h : 1 / 2 < s.potential := by
      by_contra! hf
      nlinarith [hs.pot]
    unfold State.error
    nlinarith [hs.triangle, sq_nonneg (s.radial - s.remainder),
      sq_nonneg (s.radial + s.remainder - 3 / 8)]

theorem count_states (hg : 0 < γ) (hg' : γ < 1 / 4)
    (v : Fin J → State) (hv : ∀ j, Valid γ (v j)) :
    (J : ℝ) ≤ 16 * (∑ j, (v j).error) + 48 / γ ^ 2 * ∑ j, (v j).output := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun j _ => state_cost hg hg' (hv j))
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one, Finset.sum_add_distrib, ← Finset.mul_sum] using h

/-- A finite band of retained frequencies with weights 1/(R^d M(p)).
Only its two radial moments are used. -/
structure Band where
  size : ℕ
  radius : Fin size → ℝ
  weight : Fin size → ℝ
  radius_nonneg : ∀ i, 0 ≤ radius i
  weight_nonneg : ∀ i, 0 ≤ weight i

structure Moments (B : Band) (C t : ℝ) : Prop where
  radial : ∑ i, B.weight i * (B.radius i ^ 2 - 1) ^ 2 ≤ C
  singular : ∑ i, B.weight i ≤ C * Real.log (2 / t)

def waveError (K : ℕ) (r a : ℝ) :=
  ‖wave (r * a) - wave a‖ ^ 2 + ‖wave a - taylor K (Complex.I * a)‖ ^ 2

/-- Bessel on the two error maps. A common bound on each frequency is
integrated against the potential, whose mass over all copies is I. -/
def BesselErrors (B : Band) (H b : ℝ) (K : ℕ) (I : ℝ) (v : Fin J → State) : Prop :=
  ∀ W : Fin B.size → ℝ, (∀ i a, 3 * |a| ≤ H * b → waveError K (B.radius i) a ≤ W i) →
    (∑ j, (v j).error) ≤ I * ∑ i, B.weight i * W i

theorem error_trace (hK : 1 ≤ K) (hb : 1 ≤ b) (h : H * b ≤ K)
    (htay : err H b K ^ 2 * Real.log (2 / t) ≤ 4)
    (hC : 0 ≤ C) {I : ℝ} (hI : 0 ≤ I) {B : Band} (hm : Moments B C t)
    {v : Fin J → State} (hv : BesselErrors B H b K I v) :
    (∑ j, (v j).error) ≤ I * ((H ^ 2 + 4) * C * b ^ 2) := by
  let W := fun i => (H * b) ^ 2 * (B.radius i ^ 2 - 1) ^ 2 + err H b K ^ 2
  have hw (i : Fin B.size) (a : ℝ) (ha : 3 * |a| ≤ H * b) :
      waveError K (B.radius i) a ≤ W i := by
    apply add_le_add (radial_bound (B.radius_nonneg i) (by linarith [abs_nonneg a]))
    have he := taylor_bound hK h (z := Complex.I * a) (by simpa using ha)
    exact pow_le_pow_left₀ (norm_nonneg _) he 2
  apply (hv W hw).trans
  apply mul_le_mul_of_nonneg_left _ hI
  calc
    _ = (H * b) ^ 2 * (∑ i, B.weight i * (B.radius i ^ 2 - 1) ^ 2) +
          err H b K ^ 2 * (∑ i, B.weight i) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i _ => by unfold W; ring)
    _ ≤ (H * b) ^ 2 * C + err H b K ^ 2 * (C * Real.log (2 / t)) :=
      add_le_add (mul_le_mul_of_nonneg_left hm.radial (sq_nonneg _))
        (mul_le_mul_of_nonneg_left hm.singular (sq_nonneg _))
    _ ≤ _ := by
      have hx : 1 ≤ b ^ 2 := one_le_pow₀ hb
      linarith [mul_le_mul_of_nonneg_left htay hC, mul_le_mul_of_nonneg_left hx hC]

end Packing.Filler
