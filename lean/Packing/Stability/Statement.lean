-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Section 3. The quantitative conclusions and the sequence criterion.
module
public import Packing.Stability.Counts

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal Asymptotics
namespace Packing.Stability
open Classical
variable {d : ℕ} {F S : Set (X d)} {M : ℝ} {U : X d → ℝ}

structure Enclosed (F S : Set (X d)) : Prop where
  inner : IsOpen F
  outer : IsOpen S
  bounded : Bornology.IsBounded S
  sub : F ⊆ S
  positive : 0 < vol S

def IsCube (S : Set (X d)) : Prop :=
  ∃ R : ℝ, 0 < R ∧ ∃ φ : X d ≃ᵢ X d, S = φ '' cube d R

def z (F S : Set (X d)) : ℝ := (vol (S \ F) + loss F) / vol S

theorem Enclosed.inner_bounded (h : Enclosed F S) : Bornology.IsBounded F :=
  h.bounded.subset h.sub

theorem Enclosed.volume_eq (h : Enclosed F S) : vol (S \ F) = vol S - vol F :=
  measureReal_sdiff h.sub h.inner.measurableSet h.bounded.measure_lt_top.ne

theorem Enclosed.z_mem (h : Enclosed F S) : z F S ∈ Icc (0 : ℝ) 1 := by
  constructor
  · exact div_nonneg (add_nonneg ENNReal.toReal_nonneg (loss_ge_zero F)) h.positive.le
  · rw [z, div_le_iff₀ h.positive, h.volume_eq]
    linarith [loss_le_volume F]

theorem Enclosed.mul_z (h : Enclosed F S) : vol S * z F S = vol (S \ F) + loss F :=
  mul_div_cancel₀ _ h.positive.ne'

theorem Enclosed.lower (h : Enclosed F S) (hh : H81) (hd : 1 ≤ d) :
    L d - lowerCost d * z F S ≤ N F 1 / vol S := by
  rw [le_div_iff₀ h.positive, sub_mul, mul_assoc, mul_comm (z F S), h.mul_z]
  have hgap := mul_le_mul_of_nonneg_right (lowerCost_ge d)
    (show 0 ≤ vol (S \ F) from ENNReal.toReal_nonneg)
  rw [h.volume_eq] at hgap ⊢
  linarith [lower_closed hh hd h.inner h.inner_bounded]

def CubeEstimate (d : ℕ) (c C M : ℝ) : Prop :=
  ∀ {F S : Set (X d)}, Enclosed F S → IsCube S →
    ∀ {U : X d → ℝ}, Potential F U M →
      potentialCount F 1 U ≤ L d * vol S - c * vol S * heatGain d (z F S) + C * ∫ x in F, U x

def Estimate (d : ℕ) (c C M : ℝ) : Prop :=
  ∀ {F S : Set (X d)}, Enclosed F S → ∀ {U : X d → ℝ}, Potential F U M →
    potentialCount F 1 U ≤ L d * vol S - c * vol S * heatGain d (z F S) +
      C * (loss S + ∫ x in F, U x)

/-- Theorem 3.1, equation (3.1), including omission of the exterior cost for cubes. -/
def Quantitative (d : ℕ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ M : ℝ, 0 < M → ∃ C : ℝ, 0 < C ∧
    Estimate d c C M ∧ CubeEstimate d c C M

def Criterion (d : ℕ) : Prop :=
  ∀ F S : ℕ → Set (X d), (∀ n, Enclosed (F n) (S n)) →
    (fun n => loss (S n)) =o[atTop] (fun n => vol (S n)) →
    ((fun n => N (F n) 1) ~[atTop] (fun n => L d * vol (S n)) ↔
      (fun n => vol (S n \ F n) + loss (F n)) =o[atTop] (fun n => vol (S n)))

/-- The full conclusion of the packing paper, version 1, Theorem 3.1. -/
def Bound (d : ℕ) : Prop := Quantitative d ∧ Criterion d

/-- Zero potential corollary, for use in the product argument of §9. -/
theorem Bound.zero (h : Bound d) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ {F S : Set (X d)}, IsOpen F → Bornology.IsBounded F →
      IsOpen S → Bornology.IsBounded S → F ⊆ S → 0 < vol S →
      N F 1 ≤ L d * vol S - c * vol S * heatGain d ((vol (S \ F) + loss F) / vol S) +
        C * loss S := by
  obtain ⟨c,hc,hq⟩ := h.1
  obtain ⟨C,hC,hu,_⟩ := hq 1 one_pos
  refine ⟨c,C,hc,hC,?_⟩
  intro F S hf _ hs hb hfs hv
  simpa [z] using hu ⟨hf,hs,hb,hfs,hv⟩ (Potential.zero F zero_le_one)

theorem Bound.cube_zero (h : Bound d) :
    ∃ c : ℝ, 0 < c ∧ ∀ {F S : Set (X d)}, Enclosed F S → IsCube S →
      N F 1 ≤ L d * vol S - c * vol S * heatGain d (z F S) := by
  obtain ⟨c,hc,hq⟩ := h.1
  obtain ⟨_,_,_,hu⟩ := hq 1 one_pos
  refine ⟨c,hc,?_⟩
  intro F S hs hcub
  simpa using hu hs hcub (Potential.zero F zero_le_one)

def logFactor (t : ℝ) := Real.log (Real.exp 1 / t)

theorem logFactor_eq {t : ℝ} (ht : 0 < t) : logFactor t = 1 - Real.log t := by
  rw [logFactor, Real.log_div (Real.exp_pos _).ne' ht.ne', Real.log_exp]

theorem logFactor_ge {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) : 1 ≤ logFactor t := by
  rw [logFactor_eq ht.1]
  linarith [Real.log_nonpos ht.1.le ht.2]

/-- Saving per unit of lost heat. -/
def rate (d : ℕ) (t : ℝ) := if d = 2 then t else (logFactor t ^ 4)⁻¹

theorem gain_eq (d : ℕ) (t : ℝ) : heatGain d t = t * rate d t := by
  simp only [heatGain, rate, logFactor, div_eq_mul_inv, sq]
  split <;> rfl

theorem rate_pos (d : ℕ) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) : 0 < rate d t := by
  unfold rate
  split
  · exact ht.1
  · have := zero_lt_one.trans_le (logFactor_ge ht)
    positivity

theorem rate_le (d : ℕ) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) : rate d t ≤ 1 := by
  unfold rate
  split
  · exact ht.2
  · exact inv_le_one_of_one_le₀ (one_le_pow₀ (logFactor_ge ht))

theorem rate_mono (d : ℕ) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) (ht : t ≤ 1) :
    rate d s ≤ rate d t := by
  unfold rate
  split
  · exact hst
  · have hlog := logFactor_ge (show t ∈ Ioc (0 : ℝ) 1 from ⟨hs.trans_le hst, ht⟩)
    have hle : logFactor t ≤ logFactor s := by
      rw [logFactor_eq hs, logFactor_eq (hs.trans_le hst)]
      exact sub_le_sub_left (Real.log_le_log hs hst) _
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (zero_le_one.trans hlog) hle 4)

theorem gain_nonneg (d : ℕ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ heatGain d t := by
  unfold heatGain
  split <;> positivity

theorem gain_le (d : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : heatGain d t ≤ t := by
  rw [gain_eq]
  rcases ht.1.eq_or_lt with h|h
  · simp [← h]
  · exact mul_le_of_le_one_right h.le (rate_le d ⟨h, ht.2⟩)

theorem tendsto_zero_of_gain {u : ℕ → ℝ} (hu : ∀ n, u n ∈ Icc (0 : ℝ) 1)
    (hg : Tendsto (fun n => heatGain d (u n)) atTop (𝓝 0)) : Tendsto u atTop (𝓝 0) := by
  apply tendsto_order.2
  refine ⟨fun a ha => Eventually.of_forall fun n => ha.trans_le (hu n).1, ?_⟩
  intro a ha
  by_cases ha' : a ≤ 1
  · have hr := rate_pos d (show a ∈ Ioc (0 : ℝ) 1 from ⟨ha, ha'⟩)
    filter_upwards [hg.eventually (gt_mem_nhds (mul_pos ha hr))] with n hn
    rw [gain_eq] at hn
    exact lt_of_not_ge fun h => hn.not_ge (mul_le_mul h
      (rate_mono d ha h (hu n).2) hr.le (hu n).1)
  · exact Eventually.of_forall fun n => (hu n).2.trans_lt (lt_of_not_ge ha')


/-- At zero potential the quantitative inequality controls the normalized count. -/
theorem normalized_upper {c C : ℝ} (up : Estimate d c C 1) (h : Enclosed F S) :
    N F 1 / vol S ≤ L d - c * heatGain d (z F S) + C * (loss S / vol S) := by
  have hu := up h (Potential.zero F zero_le_one)
  simp only [potentialCount_zero, Pi.zero_apply, integral_zero, add_zero] at hu
  rw [div_le_iff₀ h.positive, add_mul, mul_assoc C, div_mul_cancel₀ _ h.positive.ne']
  linarith

theorem criterion (hh : H81) (hd : 2 ≤ d) (upper : Quantitative d) : Criterion d := by
  obtain ⟨c,hc,h⟩ := upper
  obtain ⟨C,_,up,_⟩ := h 1 one_pos
  intro F S hpair hloss
  have hp (n : ℕ) := (hpair n).positive
  have hL := L_positive d
  have hzero : ∀ n, vol (S n) = 0 → loss (S n) = 0 :=
    fun n hn => ((hp n).ne' hn).elim
  have he := (Asymptotics.isLittleO_iff_tendsto hzero).mp hloss
  rw [Asymptotics.isEquivalent_iff_tendsto_one
    (Eventually.of_forall fun n => (mul_pos hL (hp n)).ne'),
    Asymptotics.isLittleO_iff_tendsto (fun n hn => ((hp n).ne' hn).elim)]
  let a (n : ℕ) := N (F n) 1 / vol (S n)
  let b (n : ℕ) := loss (S n) / vol (S n)
  let u (n : ℕ) := z (F n) (S n)
  change Tendsto (fun n => N (F n) 1 / (L d * vol (S n))) atTop (𝓝 1) ↔
    Tendsto u atTop (𝓝 0)
  change Tendsto b atTop (𝓝 0) at he
  have hu (n : ℕ) := normalized_upper up (hpair n)
  have eq (n : ℕ) : N (F n) 1 / (L d * vol (S n)) = a n / L d := by
    dsimp [a]
    ring
  simp_rw [eq]
  constructor
  · intro hlim
    have ha : Tendsto a atTop (𝓝 (L d)) := by
      simpa [hL.ne'] using hlim.mul_const (L d)
    have hi : Tendsto (fun n => (L d - a n + C * b n) / c) atTop (𝓝 0) := by
      simpa using (((tendsto_const_nhds (x := L d)).sub ha).add (he.const_mul C)).div_const c
    refine tendsto_zero_of_gain (d := d) (fun n => (hpair n).z_mem)
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hi
        (fun n => gain_nonneg d (hpair n).z_mem.1) ?_)
    · intro n
      apply (le_div_iff₀ hc).mpr
      dsimp [a, b, u]
      linarith [hu n]
  · intro hz
    have lo : Tendsto (fun n => L d - lowerCost d * u n) atTop (𝓝 (L d)) := by
      simpa using (tendsto_const_nhds (x := L d)).sub (hz.const_mul (lowerCost d))
    have hi : Tendsto (fun n => L d + C * b n) atTop (𝓝 (L d)) := by
      simpa using (tendsto_const_nhds (x := L d)).add (he.const_mul C)
    have ha : Tendsto a atTop (𝓝 (L d)) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le lo hi
        (fun n => (hpair n).lower hh (by omega)) fun n =>
          (hu n).trans (add_le_add (sub_le_self _ (mul_nonneg hc.le
            (gain_nonneg d (hpair n).z_mem.1))) le_rfl)
    simpa [hL.ne'] using ha.div_const (L d)

end Packing.Stability
