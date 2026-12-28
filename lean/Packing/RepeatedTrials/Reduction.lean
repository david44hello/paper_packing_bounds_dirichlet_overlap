-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Repeated Fourier trials for the cube estimate in section 3.
module
public import Packing.Core
public import Packing.RepeatedTrials.Budget
public import Packing.RepeatedTrials.Assembly
public import Packing.RepeatedTrials.Copies

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ComplexConjugate InnerProductSpace
namespace Packing.RepeatedTrials
open Classical Stability
variable {d n k r : ℕ} {R b A δ M : ℝ}

variable {G F S : Set (X d)} {U : X d → ℝ}

theorem constant_field (hR : 0 < R) : Nonempty (Field (∅ : Set (X d)) R 1) := by
  have hv : volume.real (cube d R) = R^d := cube_vol d hR
  refine ⟨⟨fun _ => 1, 0, ⟨aestronglyMeasurable_const,
    Eventually.of_forall (fun _ => ⟨zero_le_one,le_rfl⟩)⟩, MemLp.zero, by simp, ?_,?_,?_⟩⟩
  · simp [Stability.average,hv,div_self (pow_pos hR d).ne']
  · simp [hv]
  · intro u
    simp

/-- A single approximation assertion on the smooth compact core. -/
def Approximation (d : ℕ) (κ : Cutoffs) : Prop :=
  ∀ {R : ℝ}, 1 ≤ R → ∀ {G : Set (X d)}, IsOpen G → G ⊆ cube d R →
  ∀ {M : ℝ}, 0 < M → ∀ {W : X d → ℝ}, Potential (cube d R) W M →
  ∀ {n : ℕ}, Trials G W 1 n → ∀ {Z : ℝ}, ∀ v : Field G R Z,
  ∀ b δ : ℝ, b ∈ Ioo (0 : ℝ) (1/8) → 0 < δ →
    WindowApprox κ R b δ W v.f (PeriodicField.divCoeff R v.H) n

theorem repetition_of_approximation (hd : 2 ≤ d) (κ : Cutoffs) (h : Approximation d κ) :
    ∃ K : ℝ, 0 < K ∧ Repetition d κ K := by
  apply repetition_of_windows
  intro F S hfs hs M hM U hU b δ hb hδ
  obtain ⟨k,hk,hk'⟩ := count_space (by omega) hfs.inner hfs.inner_bounded hM hU
  refine ((tiles hfs hs).and_eventually (eventually_ge_atTop 1)).mono ?_
  rintro R ⟨⟨hR,n,⟨T⟩⟩,hR'⟩
  have hh := T.enclosed hR hfs
  obtain ⟨hw,hm⟩ := T.repeated_potential hR hfs hM hU
  have ht := T.repeated_trials hR hfs hM hU hk
  have hh' : Nonempty (Field T.domain R (z F S)) := by
    rcases T.domain.eq_empty_or_nonempty with h0|hne
    · rw [h0]
      obtain ⟨v⟩ := constant_field (d := d) hR
      exact v.reduce hfs.z_mem.1 hfs.z_mem.2
    · have reg : HeatDomain.RegularData T.domain :=
        ⟨by omega,hh.inner,hh.inner_bounded,hne⟩
      obtain ⟨v⟩ := field_of_resolvent reg hR hh.sub
      exact v.reduce hfs.z_mem.1 (T.z_le hR hfs)
  obtain ⟨v⟩ := hh'
  refine ⟨T.W U,v.f,PeriodicField.divCoeff R v.H,n*k,v.hf,hw,v.mean,hm,?_,v.budget hR,
    h hR' hh.inner hh.sub hM hw ht v b δ hb hδ⟩
  rw [T.vol_eq,Nat.cast_mul,mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr T.nonempty.ne')]
  exact div_le_div_of_nonneg_right hk' hfs.positive.le

end Packing.RepeatedTrials
