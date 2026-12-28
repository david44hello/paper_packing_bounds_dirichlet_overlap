-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Compare the half-order deficit with order one and apply Theorem 3.2 of the paper on Riesz means.
module
public import Packing.Core
public import Packing.ProductLimit.Layer

@[expose] public noncomputable section
open MeasureTheory Bornology Filter Set Topology
open scoped ENNReal
namespace Packing.ProductLimit
open Classical

variable {n r : ℕ} {B : Set (X n)} {q σ : ℝ}

/-- The lower inequality of the paper on Riesz means, version 2, Theorem 3.2. In Drum.Paper.theorem_3_2
take the first conjunct and simplify Drum.riesz at σ ≠ 0. -/
def Means32 : Prop :=
  ∀ {m : ℕ}, 1 ≤ m → ∀ {U : Set (X m)}, IsOpen U → 0 < volume U → volume U < ⊤ →
    ∀ {k s : ℝ}, 0 < k → 1 ≤ s →
      HeatDomain.loss U (((m:ℝ) + 2*s) / (12*k^2)) ≤
        vol U - HeatDomain.rieszMean s U (k^2) / (Weyl s m * k ^ ((m:ℝ) + 2*s))

theorem loss_nonneg (B : Set (X n)) {s : ℝ} (hs : 0 < s) : 0 ≤ HeatDomain.loss B s := by
  refine le_csInf ⟨_,0,(HeatDomain.testFunctions B).zero_mem,rfl⟩ ?_
  rintro _ ⟨v,_,rfl⟩
  exact HeatDomain.cost_nonneg B hs v

theorem loss_mono (B : Set (X n)) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    HeatDomain.loss B s ≤ HeatDomain.loss B t := by
  refine le_csInf ⟨_,0,(HeatDomain.testFunctions B).zero_mem,rfl⟩ ?_
  rintro _ ⟨v,hv,rfl⟩
  apply le_trans (b := HeatDomain.cost B s v)
  · refine csInf_le ⟨0,?_⟩ (mem_image_of_mem _ hv)
    rintro _ ⟨u,_,rfl⟩
    exact HeatDomain.cost_nonneg B hs u
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hst
    (integral_nonneg fun x => Finset.sum_nonneg fun _ _ => sq_nonneg _))

theorem power (n : ℕ) (σ : ℝ) (hq : 0 < q) :
    (q^2) ^ ((n:ℝ)/2 + σ) = q ^ ((n:ℝ) + 2*σ) := by
  rw [← Real.rpow_natCast_mul hq.le]
  push_cast
  congr 1
  ring

theorem higher_gap (hm : Means32) (hn : 1 ≤ n) (ho : IsOpen B) (hb : IsBounded B)
    (hne : B.Nonempty) (hq : 0 < q) (hσ : 1 ≤ σ) :
    HeatDomain.loss B (((n:ℝ)+2)/(12*q^2)) ≤ gap B σ (q^2) := by
  rw [gap, power n σ hq]
  refine le_trans ?_ (hm hn ho (ho.measure_pos _ hne) hb.measure_lt_top hq hσ)
  exact loss_mono B (by positivity)
    (div_le_div_of_nonneg_right (by linarith) (by positivity))

/-- Only the interior of the integration interval is used, since the kernel
has an integrable singularity at q². -/
theorem half_weight (hq : 0 < q) {x : ℝ} (hx : x ∈ Ioo 0 (q^2)) :
    1 / (2*q) ≤ layer (1/2) (q^2) x := by
  have ha := Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hx.2)
    (sub_le_self (q^2) hx.1.le) (by norm_num : (1:ℝ)/2 - 1 ≤ 0)
  rw [← Real.rpow_natCast_mul hq.le, Nat.cast_ofNat,
    show (2:ℝ)*(1/2-1) = -1 by norm_num, Real.rpow_neg_one] at ha
  rw [layer, show 1 / (2*q) = 1/2 * q⁻¹ by ring]
  exact mul_le_mul_of_nonneg_left ha (by norm_num)

def halfFactor (n : ℕ) : ℝ := Weyl 1 n / (2 * Weyl (1/2) n)

theorem halfFactor_pos (n : ℕ) : 0 < halfFactor n :=
  div_pos (weyl_pos zero_le_one n) (mul_pos two_pos (weyl_pos (by norm_num) n))

theorem half_gap (hn : 1 ≤ n) (ho : IsOpen B) (hb : IsBounded B)
    (hne : B.Nonempty) (hq : 0 < q) (hp : ∀ E : ℝ, 0 < E → E ≤ q^2 → polyaAt B E) :
    halfFactor n * gap B 1 (q^2) ≤ gap B (1/2) (q^2) := by
  have hE : 0 < q^2 := by positivity
  obtain ⟨i₁,e₁⟩ := primitive_gap hn ho hb hne hE
  obtain ⟨i₂,e₂⟩ := layer_gap hn ho hb hne (by norm_num : (0:ℝ) < 1/2) hE
  have hi : 1/(2*q) * (∫ t in (0:ℝ)..q^2, countGap B t) ≤
      ∫ t in (0:ℝ)..q^2, layer (1/2) (q^2) t * countGap B t := by
    rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hE.le,
      intervalIntegral.integral_of_le hE.le, integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hE.le] at i₁ i₂
    refine setIntegral_mono_on (i₁.const_mul _) i₂ measurableSet_Ioo ?_
    intro t ht
    exact mul_le_mul_of_nonneg_right (half_weight hq ht) (sub_nonneg.mpr (hp t ht.1 ht.2.le))
  rw [e₁, e₂, power n 1 hq, power n (1/2) hq,
    show (n:ℝ)+2*1 = ((n:ℝ)+2*(1/2))+1 by ring,
    Real.rpow_add_one hq.ne'] at hi
  have hw := weyl_pos (by norm_num : (0:ℝ) ≤ 1/2) n
  refine (mul_le_mul_iff_right₀ (show 0 < Weyl (1/2) n * q^((n:ℝ)+2*(1/2)) by positivity)).mp ?_
  refine le_trans (le_of_eq ?_) hi
  unfold halfFactor
  field_simp

def factor (d : ℕ) := min 1 (halfFactor (d-1))

theorem factor_pos (d : ℕ) : 0 < factor d := lt_min one_pos (halfFactor_pos _)

theorem gap_bound (hm : Means32) (hn : 1 ≤ n) (hr : 1 ≤ r)
    (ho : IsOpen B) (hb : IsBounded B) (hne : B.Nonempty) (hq : 0 < q)
    (hp : r = 1 → ∀ E : ℝ, 0 < E → E ≤ q^2 → polyaAt B E) :
    factor (n+r) * HeatDomain.loss B (((n:ℝ)+2)/(12*q^2)) ≤ gap B ((r:ℝ)/2) (q^2) := by
  have hl := loss_nonneg B (show 0 < ((n:ℝ)+2)/(12*q^2) by positivity)
  rcases eq_or_lt_of_le hr with he|he
  · subst r
    rw [Nat.cast_one, factor, Nat.add_sub_cancel]
    refine le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hl) ?_
    exact (mul_le_mul_of_nonneg_left (higher_gap hm hn ho hb hne hq le_rfl)
      (halfFactor_pos _).le).trans (half_gap hn ho hb hne hq (hp rfl))
  · have hr' : (2:ℝ) ≤ r := by exact_mod_cast he
    exact (mul_le_of_le_one_left hl (min_le_left _ _)).trans
      (higher_gap hm hn ho hb hne hq (by linarith))

end Packing.ProductLimit
