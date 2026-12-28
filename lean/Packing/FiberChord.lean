-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Direct product Fourier growth from the vertical interval field, §5.
module
public import Packing.Core
public import Packing.FiberChord.Growth
public import Packing.Product

@[expose] public noncomputable section
open MeasureTheory Set Filter
namespace Packing.FiberChord
open Packing.Product
variable {n r m : ℕ} {P : Drum n r} {C : ℝ}

local instance finalMeasure : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance finalProb : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- The chord branch of the mode removal estimate, using only direct ball growth. -/
theorem chord_at_scale {M : Modes P} {e t : ℝ} {R : Removal M e t} (D : AtScale M C R)
    (ht : admissible e t) (hc : 4 ≤ C) (ha : Angular r e C)
    (U : Fin m → Set (X (n+r))) (v : Fin m → X (n+r))
    (hu : pieces P.F U v) (hv : vertical n r v) :
    (P.q : ℝ) ≤ (∫ θ, R.charge θ) +
      P.Z * t * (constant (n+r) C * chordRate r t * P.chordM U v) := by
  obtain ⟨h₀, heq, ball⟩ := interval_growth D.basis hu hv
  let F := D.basis.lift h₀
  have pair := product_pairing (F := F) heq (D.basis.represents h₀) D.form
  have hC : 0 < C := by linarith
  have hL : 0 < L (n+r) := weyl_pos _ le_rfl
  have hB := P.chordM_nn U v
  have hz := M.Zpos
  have hd : 0 ≤ P.k ^ (n+r) * (P.k * chords U v) := by
    rw [normalized M]
    exact div_nonneg (mul_nonneg hz.le hB) hL.le
  have h := R.mean_count ht.1 (R.unfoldPhase ht.1) pair
    (R.finite_mean F (R.unfoldPhase ht.1) ht hC ha (profile_chord r ht.1
      (by linarith [ht.2.1]) (mul_nonneg hC.le hd) (fun l => ‖P.freq l‖) F.mass F.mass_nn
      (fun S i hi => (ball S _ (norm_nonneg _) hi).trans
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc hd) (norm_nonneg _)))))
  refine h.trans (add_le_add_right ?_ _)
  rw [normalized M]
  unfold constant Drum.chordM
  ring_nf
  exact le_rfl

theorem saved_by_split (hb : Berezin) (hres : ProductResolution) (n r : ℕ) (hr : 2 ≤ r) :
    ∃ c : ℝ, 0 < c ∧ ∀ P : Drum n r, Saved P c := by
  obtain ⟨e, hw⟩ := window_exists n r
  let C := max 4 (max (heatConstant n) (200 * slabConstant r e / (2*Real.pi)^r))
  have hc : 4 ≤ C := le_max_left _ _
  have hK : heatConstant n ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have ha : Angular r e C := angular_mono ((le_max_right _ _).trans (le_max_right _ _))
    (angular_estimate hr hw.pos)
  have hC : 0 < C := by linarith
  have hL : 0 < L (n+r) := weyl_pos _ le_rfl
  have h2 : 0 < L 2 := weyl_pos _ le_rfl
  have he := hw.pos
  have hk : 0 < constant (n+r) C := by unfold constant; positivity
  obtain ⟨δ, hd, hδ, hmin, ho⟩ := choose_step r hk
    (show 0 < min (e/32) (L 2 * e^2 / L (n+r)) by positivity)
  refine ⟨δ/2, by positivity, fun P => ?_⟩
  obtain ⟨T, hM⟩ := hres _ _ P
  let atStep {t : ℝ} (ht : admissible e t) :
      AtScale (P.modes T) C ((P.modes T).remove ht) :=
    ⟨P.baseSystem hK, fun θ a _ => hM θ a⟩
  by_cases hg : r = 2 → P.gap ≤ e^2 * P.W
  · have hst {g : ℝ} := step_ok (g := g) hd hδ (hmin.trans (min_le_left _ _))
    constructor
    · have ht := hst (gains r P.torsionM_nn).1
      let D := atStep ht
      exact finish_small hb hw ht hg D (D.torsion ht (by linarith) ha) (ho _ P.torsionM_nn).1
    · intro m U v hu hv
      have ht := hst (gains r (P.chordM_nn U v)).2
      let D := atStep ht
      exact finish_small hb hw ht hg D (chord_at_scale D ht hc ha U v hu hv)
        (ho _ (P.chordM_nn U v)).2
  · push Not at hg
    obtain ⟨h2', hx⟩ := hg
    have hfull {g : ℝ} := finish_large (g := g) (P.modes T) hd
      (hmin.trans (min_le_right _ _)) h2' hx.le
    exact ⟨hfull (gains r P.torsionM_nn).1.2, fun _ U v _ _ =>
      hfull (gains r (P.chordM_nn U v)).2.2⟩

theorem uniform_saved (hb : Berezin) (hres : ProductResolution) (d : ℕ) (b : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ n r : ℕ, n+r = d → 1 ≤ n → 2 ≤ r → r ≤ b →
      ∀ P : Drum n r, Saved P c := by
  induction b with
  | zero =>
    exact ⟨1, one_pos, fun _ _ _ _ _ _ _ => by omega⟩
  | succ b ih =>
    obtain ⟨c, hc, aux⟩ := ih
    by_cases h : 1 ≤ d - (b+1) ∧ 2 ≤ b+1
    · obtain ⟨c', hc', aux'⟩ := saved_by_split hb hres _ _ h.2
      refine ⟨min c c', lt_min hc hc', ?_⟩
      intro n r hn hr hr' hle P
      rcases Nat.eq_or_lt_of_le hle with he|he
      · subst r
        have hn' : n = d - (b+1) := by omega
        subst n
        exact saved_mono (aux' P) (min_le_right _ _)
      · exact saved_mono (aux _ _ hn hr hr' (by omega) P) (min_le_left _ _)
    · exact ⟨c, hc, fun n r hn hr hr' hle P => aux n r hn hr hr' (by omega) P⟩

/-- Theorem 5.1, conditional only on Berezin and the spectral resolution step.
No field construction or Fourier growth assumption is used. -/
theorem theorem_5_1 (hb : Berezin) (hres : ProductResolution) : Bound := by
  intro d _
  obtain ⟨c, hc, aux⟩ := uniform_saved hb hres d d
  refine ⟨c, hc, ?_⟩
  intro n r hd hn hr B ho hB hne R hR F hF hf sub k hk
  subst d
  exact aux n r rfl hn hr (by omega) ⟨hn,hr,B,ho,hB,hne,R,hR,F,hF,hf,sub,k,hk⟩

end Packing.FiberChord
