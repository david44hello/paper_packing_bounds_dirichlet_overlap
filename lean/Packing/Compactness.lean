-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Packing.Core

@[expose] public noncomputable section
namespace Packing

theorem exists_pos_le_gain_div_slow {d : ℕ} (_hd : 2 ≤ d)
    {A : ℝ} (hA : 0 ≤ A) :
    ∃ c : ℝ, 0 < c ∧ ∀ M : ℝ, 0 ≤ M → M ≤ A → ∀ n : ℕ,
      c ≤ (if n = 0 then gain d M else gain d M / slow d (gain d M)) := by
  let S := Set.Icc (0 : ℝ) A
  let b (M : ℝ) := if d = 2 then 1 + M else Real.log (Real.exp 1 + M)
  have hb : ContinuousOn b S := by
    by_cases h : d = 2
    · simp only [b, ite_eq_left h]
      exact continuousOn_const.add continuousOn_id
    · simp only [b, ite_eq_right h]
      have hc : ContinuousOn (fun M : ℝ => Real.exp 1 + M) S :=
        continuousOn_const.add continuousOn_id
      exact hc.log fun M hM =>
        (add_pos_of_pos_of_nonneg (Real.exp_pos 1) hM.1).ne'
  have hb_one (M : ℝ) (hM : M ∈ S) : 1 ≤ b M := by
    unfold b
    split
    · exact le_add_of_nonneg_right hM.1
    · simpa only [Real.log_exp] using
        Real.log_le_log (Real.exp_pos 1) (le_add_of_nonneg_right hM.1)
  have hden (M : ℝ) (hM : M ∈ S) : 1 ≤ (1 + M) * b M :=
    one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right hM.1) (hb_one M hM)
  have hden_pos (M : ℝ) (hM : M ∈ S) : 0 < (1 + M) * b M :=
    zero_lt_one.trans_le (hden M hM)
  have hg_eq (M : ℝ) : gain d M = ((1 + M) * b M)⁻¹ := by
    by_cases h : d = 2 <;> simp [gain, b, h, pow_two]
  have hg : ContinuousOn (gain d) S := by
    rw [funext hg_eq]
    have hc : ContinuousOn (fun M : ℝ => 1 + M) S :=
      continuousOn_const.add continuousOn_id
    exact (hc.mul hb).inv₀ fun M hM => (hden_pos M hM).ne'
  have hg_pos (M : ℝ) (hM : M ∈ S) : 0 < gain d M := by
    rw [hg_eq]
    exact inv_pos.mpr (hden_pos M hM)
  have hg_le (M : ℝ) (hM : M ∈ S) : gain d M ≤ 1 := by
    rw [hg_eq, ← one_div, div_le_iff₀ (hden_pos M hM), one_mul]
    exact hden M hM
  let t (M : ℝ) := 100 / gain d M
  have ht : ContinuousOn t S :=
    continuousOn_const.div hg fun M hM => (hg_pos M hM).ne'
  have ht_exp (M : ℝ) (hM : M ∈ S) : Real.exp 1 < t M := by
    apply (lt_div_iff₀ (hg_pos M hM)).2
    exact lt_of_le_of_lt
      (mul_le_of_le_one_right (Real.exp_pos 1).le (hg_le M hM))
      (by linarith [Real.exp_one_lt_d9])
  have ht_log (M : ℝ) (hM : M ∈ S) : 1 < Real.log (t M) := by
    simpa only [Real.log_exp] using
      Real.log_lt_log (Real.exp_pos 1) (ht_exp M hM)
  let l (M : ℝ) := Real.log (Real.log (t M))
  have hl : ContinuousOn l S := by
    have hc : ContinuousOn (fun M => Real.log (t M)) S :=
      ht.log fun M hM => ((Real.exp_pos 1).trans (ht_exp M hM)).ne'
    exact hc.log fun M hM => (zero_lt_one.trans (ht_log M hM)).ne'
  have hl_pos (M : ℝ) (hM : M ∈ S) : 0 < l M :=
    Real.log_pos (ht_log M hM)
  have hlog_pos (M : ℝ) (hM : M ∈ S) : 0 < Real.log (2 + l M) :=
    Real.log_pos (by linarith [hl_pos M hM])
  have hlog : ContinuousOn (fun M => Real.log (2 + l M)) S := by
    have hc : ContinuousOn (fun M => 2 + l M) S :=
      continuousOn_const.add hl
    exact hc.log fun M hM => by linarith [hl_pos M hM]
  let u (M : ℝ) := 1 + l M / Real.log (2 + l M)
  have hu : ContinuousOn u S :=
    continuousOn_const.add
      (hl.div hlog fun M hM => (hlog_pos M hM).ne')
  have hu_pos (M : ℝ) (hM : M ∈ S) : 0 < u M :=
    add_pos zero_lt_one (div_pos (hl_pos M hM) (hlog_pos M hM))
  have hs : ContinuousOn (fun M => slow d (gain d M)) S := by
    change ContinuousOn (fun M => u M ^ (1 - 1 / (d : ℝ))) S
    exact hu.rpow_const fun M hM => Or.inl (hu_pos M hM).ne'
  have hs_pos (M : ℝ) (hM : M ∈ S) : 0 < slow d (gain d M) := by
    change 0 < u M ^ (1 - 1 / (d : ℝ))
    exact Real.rpow_pos_of_pos (hu_pos M hM) _
  let F (M : ℝ) := gain d M / slow d (gain d M)
  have hF : ContinuousOn F S := hg.div hs fun M hM => (hs_pos M hM).ne'
  have hS : IsCompact S := isCompact_Icc
  have hSne : S.Nonempty := ⟨0, le_rfl, hA⟩
  obtain ⟨x, hx, hmin⟩ := hS.exists_isMinOn hSne hF
  obtain ⟨y, hy, hymin⟩ := hS.exists_isMinOn hSne hg
  refine ⟨min (gain d y) (F x), lt_min (hg_pos y hy) (div_pos (hg_pos x hx) (hs_pos x hx)), ?_⟩
  intro M hM hMA n
  have hm : M ∈ S := ⟨hM, hMA⟩
  split
  · exact (min_le_left _ _).trans (hymin hm)
  · exact (min_le_right _ _).trans (hmin hm)

end Packing
