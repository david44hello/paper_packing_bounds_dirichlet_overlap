-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Packing.Balance
public import Packing.Recovery

@[expose] public noncomputable section
open MeasureTheory Bornology Filter Set Topology
open scoped Function
namespace Packing

namespace Balance

/-- All quantities in these inequalities are normalized by the scaled container volume. -/
structure AtFrequency (d n : ℕ) (b c C a H A x M B Z α ζ D Y : ℝ) : Prop where
  nonneg : 0 ≤ D
  point : n = 0 → D = 0
  includeBase : Y ≤ 1-b*D
  filler : ∀ t : ℝ, 0 < t → t < 1/32 →
    Y ≤ 1-c*t+C*slow d t*D+C*t*min (psi d t*M) (chordRate d t*B)
  heatLoss : Y ≤ 1-a*heatGain d Z + H*(D+α)
  extraction : x ≤ (1+ζ)^d * Y + A*ζ⁻¹*α^(1/(d:ℝ))

variable {d n : ℕ} {b c C a H A x M B Z α ζ D Y δ W : ℝ}

lemma AtFrequency.saving (st : AtFrequency d n b c C a H A x M B Z α ζ D Y)
    (hd : 2 ≤ d) (hb : 0 < b) (hc : 0 < c) (hC : 0 < C)
    (hδ : 0 < δ) (hδ' : δ < 1/32) (hW : 0 < W)
    (hw : ∀ t : ℝ, 0 < t → t ≤ 1 → slow d (δ*t) ≤ W*slow d t)
    {g : ℝ} (hg : 0 < g ∧ g ≤ 1)
    (hm : C*min (psi d (δ*g)*M) (chordRate d (δ*g)*B) ≤ c/2) :
    Y ≤ 1 - b*(c*δ/2)/(b+C*W)*phi d n g := by
  have ht := mul_pos hδ hg.1
  have hn := st.filler (δ*g) ht ((mul_le_of_le_one_right hδ.le hg.2).trans_lt hδ')
  have hs := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (hw g hg.1 hg.2) hC.le) st.nonneg
  apply field hd hb hC (by positivity) hW hg.1 hg.2 st.nonneg st.point st.includeBase
  linarith only [hn,hs,mul_le_mul_of_nonneg_left hm ht.le]

lemma AtFrequency.all (st : AtFrequency d n b c C a H A x M B Z α ζ D Y)
    (hd : 2 ≤ d) (hb : 0 < b) (hc : 0 < c) (hC : 0 < C) (hH : 0 < H)
    (hδ : 0 < δ) (hδ' : δ < 1/32) (hW : 0 < W)
    (hw : ∀ t : ℝ, 0 < t → t ≤ 1 → slow d (δ*t) ≤ W*slow d t)
    (hp : ∀ u : ℝ, 0 ≤ u → C * psi d (δ * gain d u) * u ≤ c/2 ∧
       C * chordRate d (δ * chordGain d u) * u ≤ c/2)
    (hm : 0 ≤ M) (hB : 0 ≤ B) (hz : 0 ≤ Z) (hα : 0 ≤ α)
    {g : ℝ} (hg : g ∈ Savings d n M B Z) :
    Y ≤ 1-min (b*(c*δ/2)/(b+C*W)) (b*a/(b+H))*g + H*α := by
  have hgn := savings_nonneg hd hm hB hz hg
  have he := mul_nonneg hH.le hα
  rcases hg with rfl|rfl|hg
  · have hs := st.saving hd hb hc hC hδ hδ' hW hw (gain_ranges d hm).1
      ((mul_le_mul_of_nonneg_left (min_le_left _ _) hC.le).trans
        (by rw [← mul_assoc]; exact (hp M hm).1))
    exact hs.trans ((sub_le_sub_left (mul_le_mul_of_nonneg_right (min_le_left _ _) hgn) _).trans
      (le_add_of_nonneg_right he))
  · have hs := st.saving hd hb hc hC hδ hδ' hW hw (gain_ranges d hB).2
      ((mul_le_mul_of_nonneg_left (min_le_right _ _) hC.le).trans
        (by rw [← mul_assoc]; exact (hp B hB).2))
    exact hs.trans ((sub_le_sub_left (mul_le_mul_of_nonneg_right (min_le_left _ _) hgn) _).trans
      (le_add_of_nonneg_right he))
  · rw [mem_singleton_iff] at hg
    subst g
    exact (heat hb hH hα st.includeBase st.heatLoss).trans
      (add_le_add_left (sub_le_sub_left (mul_le_mul_of_nonneg_right (min_le_right _ _) hgn) _) _)

def Transfer (d : ℕ) : Prop :=
  ∃ b c C a H A : ℝ, 0 < b ∧ 0 < c ∧ 0 < C ∧ 0 < a ∧ 0 < H ∧ 0 < A ∧
  ∀ {n r : ℕ} {U : Set (X d)} {base : Set (X n)} {ρ α : ℝ}, Config U base r ρ α →
  ∀ k : ℝ, 0 < k → (r = 1 → ∀ E : ℝ, 0 < E → E ≤ 9*k^2/4 → polyaAt base E) →
  ∀ e : X d, ‖e‖ = 1 → ∀ ζ : ℝ, 0 < ζ → ζ < 1/2 →
    ∃ D Y, AtFrequency d n b c C a H A (ratio U k ρ) (torsionArg U k)
      (chordArg U k e) (relativeLoss U k ρ) α ζ D Y

theorem of_transfer (hd : 2 ≤ d) (transfer : Transfer d) : AlmostPacking d := by
  obtain ⟨b,c,C,a,H,A,hb,hc,hC,ha,hH,hA,ht⟩ := transfer
  obtain ⟨δ,hδ,hδ',hp⟩ := small_parameter d C (c/2) hC (by positivity)
  obtain ⟨W,hW,hw⟩ := slow_scale d hd hδ (by linarith)
  let σ := min (b*(c*δ/2)/(b+C*W)) (b*a/(b+H))
  have hσ : 0 < σ := lt_min (by positivity) (by positivity)
  obtain ⟨J,hJ,hopt⟩ := optimize_overlap d hd (A+2^d*H) (by positivity)
  refine ⟨σ,J,hσ,hJ,?_⟩
  intro n r U base ρ α conf k hk hbase
  have hm : 0 ≤ torsionArg U k :=
    div_nonneg (mul_nonneg (sq_nonneg k) (torsion_nonneg U)) ENNReal.toReal_nonneg
  have hz : 0 ≤ relativeLoss U k ρ :=
    add_nonneg (le_max_right _ _) (mul_nonneg (le_min zero_le_one
      ((show (0:ℝ) ≤ 1/2 by norm_num).trans conf.density.1))
      (div_nonneg (Stability.loss_ge_zero _) ENNReal.toReal_nonneg))
  have hall (e : X d) (he : ‖e‖ = 1) (g : ℝ)
      (hg : g ∈ Savings d n (torsionArg U k) (chordArg U k e) (relativeLoss U k ρ)) :
      ratio U k ρ ≤ 1 - σ*g + J*penalty d α := by
    have hB : 0 ≤ chordArg U k e :=
      div_nonneg (mul_nonneg hk.le (chord_nonneg _ _)) ENNReal.toReal_nonneg
    apply hopt _ _ _ conf.error.1 conf.error.2
      (sub_le_self _ (mul_nonneg hσ.le (savings_nonneg hd hm hB hz hg)))
    intro ζ hζ hζ'
    obtain ⟨D,Y,st⟩ := ht conf k hk hbase e he ζ hζ hζ'
    exact enlarge_error hd hζ hζ' conf.error hH
      (st.all hd hb hc hC hH hδ hδ' hW hw hp hm hB hz conf.error.1 hg) st.extraction
  let e : X d := EuclideanSpace.single ⟨0,by omega⟩ 1
  have he : ‖e‖ = 1 := by simp [e]
  exact ⟨hall e he _ (Or.inl rfl), fun v hv => hall v hv _ (Or.inr (Or.inl rfl)),
    hall e he _ (Or.inr (Or.inr rfl))⟩

end Balance
end Packing
