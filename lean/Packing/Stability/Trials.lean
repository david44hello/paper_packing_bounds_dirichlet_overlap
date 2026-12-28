-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Section 3. Dirichlet trials, singular-value removal and the cube limit.
module
public import Packing.Stability.Signed
public import Packing.Stability.DoubleShell

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal Asymptotics
namespace Packing.Stability
open Classical
variable {d : ℕ} {F S : Set (X d)} {M : ℝ} {U : X d → ℝ}

/-- Trial data after repetition, the linear shell conditions and approximation
by trigonometric polynomials. The coordinates have been orthonormalized for
the weight m. The δ/4 slack permits form-core approximation. -/
structure Repeated (κ : Cutoffs) (F S : Set (X d)) (U : X d → ℝ)
    (M A b δ ε R : ℝ) (n k : ℕ) where
  f : X d → ℝ
  W : X d → ℝ
  hf : Potential (cube d R) f 1
  hw : Potential (cube d R) W M
  mass_f : average R f = z F S
  mass_U : average R W = (∫ x in F, U x) / vol S
  rank : potentialCount F 1 U / vol S ≤ n / (R^d : ℝ) + A * b + ε
  T : Output n →ₗ[ℂ] Modes d
  J : Output n →ₗ[ℂ] Output k
  shell : ∀ x, retained R b (T x)
  normalized : ∀ x, weightForm R b (T x) = ‖x‖^2
  slack : ∀ x, freeForm R (T x) - potentialForm R W (T x) ≤ δ / 4 * ‖x‖^2
  row : ∀ x, perturbation κ R f (T x) ≤ A * ‖x‖^2 + ‖x‖ * ‖J x‖
  rows : ∃ r : ℕ, Nonempty (Rows J d R b A (z F S) r)

/-- The Fourier trials of §§3.4–3.5, constructed in Packing.RepeatedTrials.
Frequently at infinity allows the side lengths R to run through integer multiples. -/
def Repetition (d : ℕ) (κ : Cutoffs) (A : ℝ) : Prop :=
  ∀ {F S : Set (X d)}, Enclosed F S → IsCube S →
  ∀ {M : ℝ}, 0 < M → ∀ {U : X d → ℝ}, Potential F U M →
  ∀ b δ ε : ℝ, b ∈ Ioo (0 : ℝ) (1/8) → 0 < δ → 0 < ε →
    ∃ᶠ R in atTop, ∃ n k : ℕ, Nonempty (Repeated κ F S U M A b δ ε R n k)

namespace Repeated
variable {κ : Cutoffs} {A b δ ε R l : ℝ} {n k : ℕ}
  (p : Repeated κ F S U M A b δ ε R n k)

theorem strict (hl : 0 < l) (hd : 0 < δ) (hsmall : l * A ≤ δ / 4)
    (x : Output n) (hx : x ≠ 0) (hj : ‖p.J x‖^2 ≤ (δ / (4*l))^2 * ‖x‖^2) :
    shiftedForm κ R l b δ p.f p.W (p.T x) < 0 := by
  have hx' := sq_pos_of_pos (norm_pos_iff.mpr hx)
  have hj' : ‖p.J x‖ ≤ δ / (4*l) * ‖x‖ := by
    rw [← mul_pow] at hj
    exact le_of_sq_le_sq hj (by positivity)
  have h1 := mul_le_mul_of_nonneg_left (p.row x) hl.le
  have h2 := mul_le_mul_of_nonneg_left hj' (mul_nonneg hl.le (norm_nonneg x))
  rw [show l * ‖x‖ * (δ / (4*l) * ‖x‖) = δ / 4 * ‖x‖^2 by field_simp] at h2
  unfold shiftedForm
  rw [p.normalized]
  linarith only [h1,h2,p.slack x,mul_le_mul_of_nonneg_right hsmall hx'.le,mul_pos hd hx']

theorem restored {B q : ℝ} (hl : 0 < l) (hd : 0 < δ) (hsmall : l * A ≤ δ / 4)
    (hr : 0 < R) (hb : b ∈ Ioo (0 : ℝ) (1/8)) (hA : 0 < A) (hq : q ∈ Ioo (0 : ℝ) 1)
    (hg : CellBounds d A q R b)
    (hi : IndexLE (shiftedForm κ R l b δ p.f p.W) (retained R b) B) :
    (n : ℝ) ≤ B + (16*(A^2 * seriesCost A q) / δ^2) * l^2 * z F S * shellFactor d b * R^d := by
  obtain ⟨r,⟨rows⟩⟩ := p.rows
  obtain ⟨s,hs,cut,hcut⟩ := trace_threshold (show 0 < (δ / (4*l))^2 by positivity)
    (fun x => ‖p.J x‖^2) (fun a x => by rw [map_smul, norm_smul, mul_pow])
    (double_shell rows hr hb hA hq hg)
  have hi' := remove_constraints (E := Output n) (H := Block s)
    (form_zero κ R l b δ p.f p.W).1 hi cut p.T
    (fun x _ => p.shell x) (fun x hx hn => p.strict hl hd hsmall x hn (hcut x hx))
  simp [Output, Block] at hi'
  refine hi'.trans (add_le_add le_rfl ?_)
  have h := (le_div_iff₀ (by positivity : 0 < (δ / (4*l))^2)).mpr hs
  refine h.trans_eq ?_
  field_simp
  norm_num

end Repeated


theorem cube_bound {κ : Cutoffs} {a δ A q : ℝ} (ha : 0 < a) (hd : 0 < δ) (hA : 0 < A)
    (hq : q ∈ Ioo (0 : ℝ) 1) (cells : ∀ b ∈ Ioo (0 : ℝ) (1/8),
      ∀ᶠ R in atTop, CellBounds d A q R b)
    (h : Signed d κ a δ) (rep : Repetition d κ A) : CubeBound d := by
  let r := min (1/8) (δ / 4 / A)
  have hc : 0 < seriesCost A q := by unfold seriesCost; positivity
  let K := A + 16*(A^2 * seriesCost A q) / δ^2
  refine cube_of_trials ha (show 0 < K by unfold K; positivity)
    (show 0 < r by unfold r; positivity) ?_
  intro M hM
  obtain ⟨C,hC,hidx⟩ := h M hM
  refine ⟨C,hC,?_⟩
  intro F S hfs hs U hU l b hl hb
  have hl' : l ∈ Ioo (0 : ℝ) (1/8) := ⟨hl.1,hl.2.trans_le (min_le_left _ _)⟩
  have hsmall := (le_div_iff₀ hA).mp (hl.2.le.trans (min_le_right _ _))
  refine le_of_forall_pos_le_add fun ε he => ?_
  have he' : 0 < ε / 2 := by positivity
  obtain ⟨R,⟨n,k,⟨p⟩⟩,hg,hR,hidx'⟩ :=
    ((rep hfs hs hM hU b δ (ε/2) hb hd he').and_eventually
      ((cells b hb).and ((eventually_gt_atTop (0:ℝ)).and
        (hidx l b δ (ε/2) hl' hb ⟨hd,le_rfl⟩ he')))).exists
  have hdim := p.restored hl.1 hd hsmall hR hb hA hq hg (hidx' p.f p.W p.hf p.hw)
  rw [p.mass_f,p.mass_U,← add_mul] at hdim
  have hnorm := (div_le_iff₀ (pow_pos hR d)).mpr hdim
  have hfac : 0 ≤ shellFactor d b := by unfold shellFactor; split <;> positivity
  have hz := hfs.z_mem.1
  have hb' := hb.1
  have hrest : 0 ≤ A * l^2 * z F S * shellFactor d b := by positivity
  have hwidth : 0 ≤ 16*(A^2 * seriesCost A q) / δ^2 * b := by positivity
  unfold K
  linarith only [hnorm,p.rank,hrest,hwidth]

end Packing.Stability
