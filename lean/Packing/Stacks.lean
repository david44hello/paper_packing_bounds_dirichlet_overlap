-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Packing.Foundations

@[expose] public noncomputable section
open MeasureTheory Bornology Filter Set Topology
open scoped Function
namespace Packing

/-- Corollary 9.2. The constants depend only on the dimension and filling ratio. -/
def Stacks : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∀ v : ℝ, 0 < v → ∃ c ε : ℝ, 0 < c ∧ 0 < ε ∧
    ∀ {n r : ℕ} {U : Set (X (m+1))} {B : Set (X n)} {b ρ α : ℝ},
      Boxes.Stack U v b → Config U B r ρ α → 1 - ε ≤ ρ → α ≤ ε →
      (r = 1 → ∀ E : ℝ, 0 < E → polyaAt B E) →
      ∀ k : ℝ, 0 < k →
        c * vol U * k^(m+1) / (1+k*b) ≤ L (m+1) * vol U * k^(m+1) - N U (k^2)

private theorem small_ratio {ρ x a : ℝ} (ha : 0 < a) (hρ : ρ ≤ 2)
    (hρ' : 1 - a/4 ≤ ρ) (hx : ρ * x ≤ 1 - a + a/4)
    (hρpos : 0 < ρ) : a/4 ≤ 1 - x := by
  have hp : ρ * (a/4) ≤ a/2 := by nlinarith
  apply le_of_mul_le_mul_left _ hρpos
  linarith

theorem corollary_9_2_of_bounds (high : Boxes.Bound)
    (almost : ∀ d, 2 ≤ d → AlmostPacking d) : Stacks := by
  intro m hm v hv
  have hd : 2 ≤ m+1 := by omega
  obtain ⟨c₀,K,hc₀,hK,hhigh⟩ := high m hm v hv
  obtain ⟨c,C,hc,hC,hall⟩ := almost (m+1) hd
  obtain ⟨g,hg,hgmin⟩ := exists_pos_le_gain_div_slow hd
    (show 0 ≤ 16*K^2 by positivity)
  have hL := L_pos (m+1)
  obtain ⟨ε,hε,hεg,hεC⟩ := penalty_small hd C (c*g/4) (by positivity)
  let c' := min c₀ (c*g/4 * L (m+1))
  have hc' : 0 < c' := lt_min hc₀ (by positivity)
  refine ⟨c',ε,hc',hε,?_⟩
  intro n r U B b ρ α hstack hconf hρ hα hbase k hk
  have hb := hstack.pos
  have hV := vol_pos hconf.op hconf.bd hconf.ne
  have hkpow := pow_pos hk (m+1)
  have hkb := mul_pos hk hb
  by_cases hlarge : K ≤ k*b
  · refine le_trans ?_ (hhigh U b k hstack hk hlarge)
    have hc'₀ : c' ≤ c₀ := min_le_left _ _
    gcongr
    linarith
  have hM : torsionArg U k ≤ 16*K^2 := by
    apply (div_le_iff₀ hV).mpr
    calc
      _ ≤ k^2 * (16*b^2*vol U) := mul_le_mul_of_nonneg_left hstack.torsion_le (sq_nonneg _)
      _ = 16*(k*b)^2*vol U := by ring
      _ ≤ 16*K^2*vol U := by gcongr; exact (not_le.mp hlarge).le
  have hM0 : 0 ≤ torsionArg U k :=
    div_nonneg (mul_nonneg (sq_nonneg _) (torsion_nonneg U)) hV.le
  have hs : g ≤ phi (m+1) n (gain (m+1) (torsionArg U k)) := hgmin _ hM0 hM n
  have hcost : C * penalty (m+1) α ≤ c*g/4 :=
    (mul_le_mul_of_nonneg_left (penalty_mono _ hconf.error.1 hα) hC.le).trans hεC
  have hmain := (hall hconf k hk (fun hr E hE _ => hbase hr E hE)).1
  have hrpos : 0 < ρ := lt_of_lt_of_le (by norm_num) hconf.density.1
  have hratio : ρ * (N U (k^2) / (L (m+1) * k^(m+1) * vol U)) ≤ 1 - c*g + c*g/4 := by
    rw [← mul_div_assoc]
    exact hmain.trans (add_le_add
      (sub_le_sub_left (mul_le_mul_of_nonneg_left hs hc.le) _) hcost)
  have hh := small_ratio (mul_pos hc hg) hconf.density.2
    ((sub_le_sub_left hεg 1).trans hρ) hratio hrpos
  have hs' : N U (k^2) ≤ (1 - c*g/4) * (L (m+1) * k^(m+1) * vol U) :=
    (div_le_iff₀ (by positivity)).mp (by linarith only [hh])
  calc
    _ ≤ c' * vol U * k^(m+1) := div_le_self (by positivity) (by linarith)
    _ ≤ c*g/4 * L (m+1) * vol U * k^(m+1) := by
      have hc'₂ : c' ≤ c*g/4 * L (m+1) := min_le_right _ _
      gcongr
    _ ≤ _ := by linarith only [hs']

end Packing
