-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Repeated Fourier trials for the cube estimate in section 3.
module
public import Packing.Core
public import Packing.RepeatedTrials.Corrected

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ComplexConjugate InnerProductSpace
namespace Packing.RepeatedTrials
open Classical Stability
variable {d n k r : ℕ} {R b A δ M : ℝ}

variable {F S : Set (X d)} {U : X d → ℝ} {κ : Cutoffs} {Z : ℝ}

/-- The analytic approximation problem on one torus. The subspace consists
of finite Fourier truncations before the shell cut. -/
def WindowApprox (κ : Cutoffs) (R b δ : ℝ) (W f : X d → ℝ) (D : Lattice d → ℂ)
    (n : ℕ) : Prop :=
  ∃ V : Submodule ℂ (Modes d), Module.Finite ℂ V ∧ n ≤ Module.finrank ℂ V ∧
    ∀ a ∈ V, retained R b a →
      freeForm R a - potentialForm R W a ≤ δ / 4 * weightForm R b a ∧
      smallDefect κ R b f D a

theorem assemble {L : ℝ} (hL : ∀ p q : Lattice d,
    ‖B κ R p q - diag κ R p‖ ≤ L * ‖wave R (p-q)‖)
    (ha : rowCost L ≤ A) (hc : Radial.bandCost d ≤ A)
    (hR : 1 ≤ R) (hu : R⁻¹ ≤ b) (hb : b ∈ Ioo (0 : ℝ) (1/8))
    {ε : ℝ} (he : 0 < ε) {W f : X d → ℝ} {D : Lattice d → ℂ}
    (hf : Potential (cube d R) f 1) (hw : Potential (cube d R) W M)
    (hfm : average R f = z F S) (hwm : average R W = (∫ x in F, U x) / vol S)
    (hr : potentialCount F 1 U / vol S ≤ n / (R^d : ℝ))
    (hD : Budget R (z F S) f D) (hv : WindowApprox κ R b δ W f D n) :
    ∃ n k : ℕ, Nonempty (Repeated κ F S U M A b δ ε R n k) := by
  obtain ⟨V,hV,hdim,hv⟩ := hv
  obtain ⟨Y,hY,hsub,hs,hrank⟩ := shell_cut hR hu hb V hV
  obtain ⟨T,ht,hn⟩ := normalize hb hY hs
  have hcut (x) := hs _ (ht x)
  have hr' := zero_lt_one.trans_le hR
  obtain ⟨k,J,hj,rows⟩ := rows_of_budget hr' hb hf hD hL ha T hcut hn
    (fun x => (hv _ (hsub (ht x)) (hcut x)).2)
  refine ⟨Module.finrank ℂ Y,k,⟨⟨f,W,hf,hw,hfm,hwm,?_,T,J,hcut,hn,?_,hj,rows⟩⟩⟩
  · refine hr.trans (le_trans ?_ (le_add_of_nonneg_right he.le))
    rw [div_le_iff₀ (pow_pos hr' d),add_mul,div_mul_cancel₀ _ (pow_pos hr' d).ne']
    have hh := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hc (pow_pos hr' d).le) hb.1.le
    linarith only [hrank,hh,(Nat.cast_le.mpr hdim : (n:ℝ) ≤ Module.finrank ℂ V)]
  · intro x
    rw [← hn]
    exact (hv _ (hsub (ht x)) (hcut x)).1

theorem repetition_of_windows (κ : Cutoffs)
    (h : ∀ {F S : Set (X d)}, Enclosed F S → IsCube S →
      ∀ {M : ℝ}, 0 < M → ∀ {U : X d → ℝ}, Potential F U M →
      ∀ b δ : ℝ, b ∈ Ioo (0 : ℝ) (1/8) → 0 < δ →
      ∃ᶠ R in atTop, ∃ (W f : X d → ℝ) (D : Lattice d → ℂ) (n : ℕ),
        Potential (cube d R) f 1 ∧ Potential (cube d R) W M ∧
        average R f = z F S ∧ average R W = (∫ x in F, U x) / vol S ∧
        potentialCount F 1 U / vol S ≤ n / (R^d : ℝ) ∧
        Nonempty (Budget R (z F S) f D) ∧ WindowApprox κ R b δ W f D n) :
    ∃ K : ℝ, 0 < K ∧ Repetition d κ K := by
  obtain ⟨L,_,hL⟩ := B_lipschitz (d := d) κ
  refine ⟨max (rowCost L) (Radial.bandCost d), lt_max_of_lt_left
    (by unfold rowCost; positivity), ?_⟩
  intro F S hfs hs M hm U hU b δ ε hb hd he
  have hu : ∀ᶠ R : ℝ in atTop, R⁻¹ ≤ b := (tendsto_inv_atTop_zero.eventually
    (ge_mem_nhds hb.1))
  apply ((h hfs hs hm hU b δ hb hd).and_eventually ((eventually_ge_atTop 1).and hu)).mono
  rintro R ⟨⟨W,f,D,n,hf,hw,hfm,hwm,hr,⟨hD⟩,hv⟩,hR,hb'⟩
  exact assemble (hL R) (le_max_left _ _) (le_max_right _ _) hR hb' hb he
    hf hw hfm hwm hr hD hv

end Packing.RepeatedTrials
