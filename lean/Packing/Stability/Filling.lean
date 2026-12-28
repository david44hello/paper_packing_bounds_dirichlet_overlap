-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Section 3. Filling and summation of local gains.
module
public import Packing.Stability.Optimization
public import Packing.Stability.DirectSum

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal Asymptotics
namespace Packing.Stability
open Classical
variable {d : ℕ} {F S : Set (X d)} {M : ℝ} {U : X d → ℝ}

/-- Scaling the rate gives a linear lower bound with a loss below the threshold q*t.
This replaces the convexity and doubling argument in the last paragraph of §3.6. -/
theorem rate_scale (d : ℕ) {t q : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) (hq : q ∈ Ioc (0 : ℝ) 1) :
    rate d q * rate d t ≤ rate d (q * t) := by
  unfold rate
  split
  · exact le_rfl
  · have ht1 := logFactor_ge ht
    have hq1 := logFactor_ge hq
    have hqt : q * t ∈ Ioc (0 : ℝ) 1 :=
      ⟨mul_pos hq.1 ht.1, (mul_le_of_le_one_right hq.1.le ht.2).trans hq.2⟩
    have hqt1 := logFactor_ge hqt
    have h : logFactor (q * t) ≤ logFactor q * logFactor t := by
      have hlog : logFactor (q * t) = logFactor q + logFactor t - 1 := by
        rw [logFactor_eq hqt.1, logFactor_eq hq.1, logFactor_eq ht.1,
          Real.log_mul hq.1.ne' ht.1.ne']
        ring
      nlinarith [mul_nonneg (sub_nonneg.mpr hq1) (sub_nonneg.mpr ht1)]
    rw [← mul_inv, ← mul_pow]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (zero_le_one.trans hqt1) h _)

theorem gain_support (d : ℕ) {t q u : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1)
    (hq : q ∈ Ioc (0 : ℝ) 1) (hu : u ∈ Icc (0 : ℝ) 1) :
    rate d q * rate d t * (u - q * t) ≤ heatGain d u := by
  have hc := mul_pos (rate_pos d hq) (rate_pos d ht)
  rcases le_total u (q * t) with h|h
  · exact (mul_nonpos_of_nonneg_of_nonpos hc.le (sub_nonpos.mpr h)).trans (gain_nonneg d hu.1)
  · rw [gain_eq, mul_comm u]
    exact mul_le_mul ((rate_scale d ht hq).trans (rate_mono d (mul_pos hq.1 ht.1) h hu.2))
      (sub_le_self _ (mul_pos hq.1 ht.1).le) (sub_nonneg.mpr h)
      (rate_pos d ⟨(mul_pos hq.1 ht.1).trans_le h, hu.2⟩).le

theorem aggregate {m : ℕ} (d : ℕ) {t V E q : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hq : q ∈ Ioc (0 : ℝ) 1) (he : 0 ≤ E) {w u : Fin m → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hu : ∀ i, u i ∈ Icc (0 : ℝ) 1)
    (hs : q * (∑ i, w i) ≤ V / 2)
    (hz : V * t - E ≤ ∑ i, w i * u i) :
    rate d q / 2 * V * heatGain d t - E ≤ ∑ i, w i * heatGain d (u i) := by
  rcases ht.1.eq_or_lt with h0|hp
  · simp only [← h0, gain_eq d 0, zero_mul, mul_zero, zero_sub]
    exact (neg_nonpos.mpr he).trans
      (Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (gain_nonneg d (hu i).1))
  have ht' : t ∈ Ioc (0 : ℝ) 1 := ⟨hp, ht.2⟩
  let r := rate d q * rate d t
  have hr : 0 < r := mul_pos (rate_pos d hq) (rate_pos d ht')
  have hr' : r ≤ 1 := (mul_le_of_le_one_right (rate_pos d hq).le
    (rate_le d ht')).trans (rate_le d hq)
  have hs' : V * t / 2 - E ≤ (∑ i, w i * u i) - (∑ i, w i) * (q*t) := by
    linarith only [hz, mul_le_mul_of_nonneg_right hs hp.le]
  calc
    _ ≤ r * (V * t / 2 - E) := by
      rw [gain_eq]
      have he' := mul_le_of_le_one_left he hr'
      unfold r at *
      linarith only [he']
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_left hs' hr.le).trans ?_
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← mul_sub, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (gain_support d ht' hq (hu i)) (hw i)

/-- Data from the selection, localization and cutoff arguments of §3.6.
The filler and the localized domain are disjoint open subsets of the same cube.
The potential on their union is zero on the filler. -/
structure Filling (F S : Set (X d)) (U : X d → ℝ) (K B M' : ℝ) (m : ℕ) where
  Q : Fin m → Set (X d)
  G : Fin m → Set (X d)
  D : Fin m → Set (X d)
  W : Fin m → X d → ℝ
  enc : ∀ i, Enclosed (D i ∪ G i) (Q i)
  cubes : ∀ i, IsCube (Q i)
  op : ∀ i, IsOpen (G i)
  inside : ∀ i, IsOpen (D i) ∧ D i ⊆ F
  disjoint : ∀ i, Disjoint (D i) (G i)
  pot : ∀ i, Potential (D i ∪ G i) (W i) M'
  vanishes : ∀ i, ∀ x ∈ G i, W i x = 0
  total : (∑ i, vol (Q i)) ≤ K * vol S
  coverage : vol S - K * loss S ≤ ∑ i, vol (S ∩ Q i)
  overlap : (∑ i, vol (S ∩ Q i)) ≤ vol S + K * loss S
  fill : (∑ i, |vol (Q i \ S) - vol (G i)|) + (∑ i, loss (G i)) ≤ K * loss S
  recovered : (∑ i, (vol (D i ∪ G i) - loss (D i ∪ G i))) ≤
    vol F - loss F + (∑ i, vol (G i)) + K * loss S
  cost : (∑ i, ∫ x in D i ∪ G i, W i x) ≤ B * (loss S + ∫ x in F, U x)
  keep : potentialCount F 1 U ≤ (∑ i, potentialCount (D i) 1 (W i)) + B * loss S

/-- Localization in §3.6, proved in Packing.Exterior. K depends only on d. -/
def Localization (d : ℕ) : Prop :=
  ∃ K : ℝ, 1 ≤ K ∧ ∀ M : ℝ, 0 < M → ∃ B M' : ℝ, 0 < B ∧ 0 < M' ∧
    ∀ {F S : Set (X d)}, Enclosed F S → ∀ {U : X d → ℝ}, Potential F U M →
      ∃ m : ℕ, Nonempty (Filling F S U K B M' m)


namespace Filling
variable {m : ℕ} {K B M' : ℝ} (p : Filling F S U K B M' m)

theorem excess (hs : Enclosed F S) :
    |((∑ i, vol (p.Q i)) - ∑ i, vol (p.G i)) - ∑ i, vol (S ∩ p.Q i)| +
      (∑ i, loss (p.G i)) ≤ K * loss S := by
  have he (i : Fin m) : vol (p.Q i) - vol (p.G i) - vol (S ∩ p.Q i) =
      vol (p.Q i \ S) - vol (p.G i) := by
    have hh : vol (p.Q i \ S) + vol (p.Q i ∩ S) = vol (p.Q i) :=
      measureReal_sdiff_add_inter hs.outer.measurableSet (p.enc i).bounded.measure_lt_top.ne
    rw [inter_comm] at hh
    linarith
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  simp_rw [he]
  exact (add_le_add (Finset.abs_sum_le_sum_abs _ _) le_rfl).trans p.fill

theorem total_gaps (hs : Enclosed F S) :
    ((∑ i, vol (p.Q i)) - ∑ i, vol (p.G i)) ≤ vol S + 2 * K * loss S ∧
    (∑ i, loss (p.G i)) ≤ K * loss S ∧
    vol S * z F S - 3 * K * loss S ≤ ∑ i, vol (p.Q i) * z (p.D i ∪ p.G i) (p.Q i) := by
  have hex := p.excess hs
  have hn : 0 ≤ ∑ i, loss (p.G i) := Finset.sum_nonneg fun i _ => loss_ge_zero _
  have hg := abs_le.mp (le_sub_iff_add_le.mpr hex)
  refine ⟨by linarith only [p.overlap, hn, hg.2], ?_, ?_⟩
  · exact (le_add_of_nonneg_left (abs_nonneg _)).trans hex
  · have he (i : Fin m) : vol (p.Q i) * z (p.D i ∪ p.G i) (p.Q i) =
        vol (p.Q i) - (vol (p.D i ∪ p.G i) - loss (p.D i ∪ p.G i)) := by
      rw [(p.enc i).mul_z, (p.enc i).volume_eq]
      ring
    simp_rw [he]
    rw [Finset.sum_sub_distrib, hs.mul_z, hs.volume_eq]
    linarith only [p.coverage, hn, hg.1, p.recovered]

theorem gain_sum (hs : Enclosed F S) (hk : 1 ≤ K) :
    rate d (1/(2*K)) / 2 * vol S * heatGain d (z F S) - 3 * K * loss S ≤
    ∑ i, vol (p.Q i) * heatGain d (z (p.D i ∪ p.G i) (p.Q i)) := by
  have hk' : 0 < K := by linarith
  have hq : 1/(2*K) ∈ Ioc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_iff₀ (by positivity : 0 < 2*K)).mpr (by linarith)⟩
  refine aggregate d hs.z_mem hq (mul_nonneg (by positivity) (loss_ge_zero S))
    (fun i => (p.enc i).positive.le) (fun i => (p.enc i).z_mem) ?_ (p.total_gaps hs).2.2
  exact (mul_le_mul_of_nonneg_left p.total hq.1.le).trans_eq (by field_simp)

include p in
theorem estimate (hh : H81) (hd : 1 ≤ d) (hs : Enclosed F S) (hU : Potential F U M)
    (hk : 1 ≤ K) (hb : 0 < B) (hm : 0 < M') {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (cubeEst : CubeEstimate d c C M') :
    potentialCount F 1 U ≤ L d * vol S - (c * (rate d (1/(2*K)) / 2)) * vol S *
      heatGain d (z F S) + ((2 * L d + lowerCost d + 3*c)*K + B + C*B) *
      (loss S + ∫ x in F, U x) := by
  have hlocal (i : Fin m) : potentialCount (p.D i) 1 (p.W i) ≤
      L d * (vol (p.Q i) - vol (p.G i)) -
      c * (vol (p.Q i) * heatGain d (z (p.D i ∪ p.G i) (p.Q i))) +
      C * (∫ x in p.D i ∪ p.G i, p.W i x) + lowerCost d * loss (p.G i) := by
    have hdir := direct_sum_le hd (p.inside i).1 (p.op i) (p.enc i).inner_bounded
      (p.disjoint i) hm.le (p.pot i) (p.vanishes i) 1
    have hlow := lower_closed hh hd (p.op i) ((p.enc i).inner_bounded.subset subset_union_right)
    linarith only [hdir, hlow, cubeEst (p.enc i) (p.cubes i) (p.pot i)]
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => hlocal i
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
  obtain ⟨hv,hl,_⟩ := p.total_gaps hs
  have hL := L_positive d
  have hlo := hL.le.trans (lowerCost_ge d)
  have hkp : 0 < K := by linarith
  have hcost := mul_nonneg (show 0 ≤ (2 * L d + lowerCost d + 3*c)*K + B by positivity)
    hU.nonneg
  linarith only [hsum, p.keep, mul_le_mul_of_nonneg_left hv hL.le,
    mul_le_mul_of_nonneg_left hl hlo, mul_le_mul_of_nonneg_left (p.gain_sum hs hk) hc.le,
    mul_le_mul_of_nonneg_left p.cost hC.le, hcost]

end Filling

/-- The dimensional coefficient of the saving is uniform in the potential cap. -/
theorem quantitative_of_cubes (hh : H81) (hd : 2 ≤ d) (loc : Localization d)
    (cb : CubeBound d) : Quantitative d := by
  obtain ⟨K,hk,localize⟩ := loc
  obtain ⟨c,hc,cubes⟩ := cb
  have hk' : 0 < K := by linarith
  have hq : 1/(2*K) ∈ Ioc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_iff₀ (by positivity : 0 < 2*K)).mpr (by linarith)⟩
  have hr := rate_pos d hq
  refine ⟨c * (rate d (1/(2*K)) / 2), by positivity, ?_⟩
  intro M hM
  obtain ⟨B,M',hb,hm,h⟩ := localize M hM
  obtain ⟨C,hC,cb'⟩ := cubes M' hm
  obtain ⟨C₀,hC₀,cb₀⟩ := cubes M hM
  let A := (2 * L d + lowerCost d + 3*c)*K + B + C*B
  refine ⟨max A C₀, hC₀.trans_le (le_max_right _ _), ?_, ?_⟩
  · intro F S hs U hU
    obtain ⟨m,⟨p⟩⟩ := h hs hU
    exact (p.estimate hh (by omega) hs hU hk hb hm hc hC cb').trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right (le_max_left A C₀)
        (add_nonneg (loss_ge_zero S) hU.nonneg)))
  · intro F S hs hcube U hU
    have hle : c * (rate d (1/(2*K)) / 2) ≤ c :=
      mul_le_of_le_one_right hc.le (by linarith [rate_le d hq])
    refine (cb₀ hs hcube hU).trans (add_le_add (sub_le_sub_left ?_ _)
      (mul_le_mul_of_nonneg_right (le_max_right A C₀) hU.nonneg))
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle hs.positive.le)
      (gain_nonneg d hs.z_mem.1)

end Packing.Stability
