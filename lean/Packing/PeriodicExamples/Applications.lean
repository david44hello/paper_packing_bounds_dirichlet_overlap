-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Packing.Core
public import Packing.PeriodicExamples.Configurations
public import Packing.Stacks
public import Packing.Products

@[expose] public noncomputable section
open MeasureTheory Bornology Filter Set Topology
open scoped Pointwise
namespace Packing.Periodic

open Boxes

/-- Apply the three estimates with the periodic overlap fraction itself, sharing
the constants over all choices of bases, lattices and representative counts. -/
theorem periodic_estimates {d : ℕ} (ha : AlmostPacking d) :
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
      ratio U k ρ ≤ 1 - c * heatGain d (relativeLoss U k ρ) + C * penalty d α := by
  obtain ⟨c,C,hc,hC,H⟩ := ha
  refine ⟨c,C,hc,hC,?_⟩
  intro n r m hd b U B P ho hb hn hBo hBb hBn hr hP ρ hρ hρ' k hk hbase
  subst d ρ
  exact H (periodic_config b ho hb hn hBo hBb hBn hr hP hρ') k hk hbase

/-- Unique parts fit in the box. This gives the upper density restriction automatically
when the affected fraction is at most half. -/
lemma density_upper {d n r : ℕ} {V : Set (X d)} {B : Set (X n)} {ρ α : ℝ}
    (ho : IsOpen V) (hBo : IsOpen B) (hBb : IsBounded B) (hBn : B.Nonempty)
    (h : productDensity V B r ρ α) (hα : α ≤ 1/2) : ρ ≤ 2 := by
  obtain ⟨hd,R,M,hR,_,hs,ht⟩ := h
  apply le_of_tendsto ht
  filter_upwards with j
  obtain ⟨P,hP,herr⟩ := hs j
  obtain ⟨_,hbd,hvol⟩ := box_data hd hBo hBb (hR j)
  have hp := mul_pos (pow_pos (hR j) r) (vol_pos hBo hBb hBn)
  have ht' : 0 ≤ totVol P := Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  rw [div_le_iff₀ hp, ← hP.total ho]
  rcases ht'.eq_or_lt with hzero | hpos
  · rw [← hzero]
    positivity
  have ha := (herr hpos).trans hα
  rw [overlap, div_le_iff₀ hpos] at ha
  have hu := totVol_sub_sum_vol_affected_le_vol (hP.opens ho) hbd (fun i => (hP i).1) ⊥
  rw [hvol] at hu
  linarith

/-- Near-unit density and small periodic overlap suffice for the projection example.
There is no extra upper density hypothesis. -/
theorem projected_near {n r d : ℕ} (hd : n+r = d) {V : Set (X d)}
    (F : X d ≃ᵢ X (n+r)) (b : Basis r) (hr : 1 ≤ r)
    (ho : IsOpen V) (hb : IsBounded V) (hn : V.Nonempty)
    (hρ : 1/2 ≤ vol V / (covol b * vol (projection n r (F '' V))))
    (hα : fraction n (F '' V) b ≤ 1/2) :
    Config V (projection n r (F '' V)) r (vol V / (covol b * vol (projection n r (F '' V))))
      (fraction n (F '' V) b) := by
  refine projected_config hd F b hr ho hb hn ⟨hρ,?_⟩
  subst d
  have hQ : copies V (cylinder (projection n r (F '' V)) r) (fun _ : Fin 1 => F '' V) :=
    fun _ => ⟨subset_cylinder _, F,rfl⟩
  obtain ⟨_,h⟩ := exists_motif ho hb hn hQ
  exact density_upper ho (projection_open (F.toHomeomorph.isOpenMap _ ho))
    (projection_bd (F.isometry.lipschitzWith.isBounded_image hb))
    (projection_ne (hn.image _)) (h.single_density b) hα

/-- The stacks corollary with the actual projection and a single periodic orbit.
The free plane may be chosen by any rigid change of coordinates. -/
theorem projected_bound (hs : Stacks) (m : ℕ) (hm : 2 ≤ m) (v : ℝ) (hv : 0 < v) :
    ∃ c ε : ℝ, 0 < c ∧ 0 < ε ∧
      ∀ {n r : ℕ} (_hd : n+r = m+1) (_hr : 1 ≤ r)
        (F : X (m+1) ≃ᵢ X (n+r)) (b : Basis r) {V : Set (X (m+1))} {s : ℝ},
        Stack V v s →
        1-ε ≤ vol V / (covol b * vol (projection n r (F '' V))) →
        fraction n (F '' V) b ≤ ε →
        (r = 1 → ∀ E : ℝ, 0 < E → polyaAt (projection n r (F '' V)) E) →
        ∀ k : ℝ, 0 < k →
          c * vol V * k^(m+1) / (1+k*s) ≤ L (m+1) * vol V * k^(m+1) - N V (k^2) := by
  obtain ⟨c,ε,hc,hε,H⟩ := hs m hm v hv
  refine ⟨c,min ε (1/2),hc,lt_min hε (by norm_num),?_⟩
  rintro n r hd hr F b V s ⟨A,D,h⟩ hρ hα
  have he := min_le_right ε (1/2)
  have he' := min_le_left ε (1/2)
  have hconf := projected_near hd F b hr h.op h.bd h.ne (by linarith) (hα.trans he)
  exact H ⟨A,D,h⟩ hconf ((sub_le_sub_left he' 1).trans hρ) (hα.trans he')

end Packing.Periodic
