-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Section 3. Variational counts and comparison at fixed time.
module
public import Packing.Core

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal Asymptotics
namespace Packing.Stability
open Classical
variable {d : ℕ} {F S : Set (X d)} {M : ℝ} {U : X d → ℝ}

/-- The values of the potential off the domain play no role. -/
def Potential (F : Set (X d)) (U : X d → ℝ) (M : ℝ) : Prop :=
  AEStronglyMeasurable U (volume.restrict F) ∧ ∀ᵐ x ∂volume.restrict F, U x ∈ Icc 0 M

def upperBounds (F : Set (X d)) (U : X d → ℝ) (k : ℕ) : Set ℝ :=
  {m | ∃ W : Submodule ℝ (X d → ℝ),
    W ≤ HeatDomain.testFunctions F ∧ Module.finrank ℝ W = k + 1 ∧
    ∀ u ∈ W, HeatDomain.energy u - (∫ x in F, U x * u x ^ 2) ≤ m * HeatDomain.mass u}

/-- Min-max on the same real smooth compact core as HeatDomain. -/
def potentialEigenvalue (F : Set (X d)) (U : X d → ℝ) (k : ℕ) : ℝ :=
  sInf (upperBounds F U k)

/-- Closed count of the Dirichlet Laplacian minus the potential. -/
def potentialCount (F : Set (X d)) (E : ℝ) (U : X d → ℝ) : ℝ :=
  if F = ∅ then 0 else ({k | potentialEigenvalue F U k ≤ E}.ncard : ℝ)

@[simp] theorem potentialEigenvalue_zero (F : Set (X d)) (k : ℕ) :
    potentialEigenvalue F 0 k = HeatDomain.eigenvalue F k := by
  simp [potentialEigenvalue, upperBounds, HeatDomain.eigenvalue, HeatDomain.dirichletUpperBounds]

@[simp] theorem potentialCount_zero (F : Set (X d)) (E : ℝ) :
    potentialCount F E 0 = N F E := by
  by_cases h : F = ∅ <;> simp [potentialCount, N, HeatDomain.count, h]

theorem Potential.zero (F : Set (X d)) (hM : 0 ≤ M) : Potential F 0 M :=
  ⟨aestronglyMeasurable_const, Eventually.of_forall fun _ => ⟨le_rfl, hM⟩⟩

theorem Potential.nonneg (hU : Potential F U M) : 0 ≤ ∫ x in F, U x :=
  integral_nonneg_of_ae (hU.2.mono fun _ h => h.1)

theorem upperBounds_nonempty (hd : 1 ≤ d) (ho : IsOpen F) (hne : F.Nonempty)
    (hU : Potential F U M) (k : ℕ) : (upperBounds F U k).Nonempty := by
  obtain ⟨m, W, hw, hdim, hm⟩ := HeatDomain.tests_available hd ho hne k
  refine ⟨m, W, hw, hdim, fun u hu => (sub_le_self _ ?_).trans (hm u hu)⟩
  exact integral_nonneg_of_ae (hU.2.mono fun _ h => mul_nonneg h.1 (sq_nonneg _))

theorem eigenvalue_lower_bound (hM : 0 ≤ M) (hU : Potential F U M) (k : ℕ) :
    HeatDomain.eigenvalue F k - M ∈ lowerBounds (upperBounds F U k) := by
  rintro a ⟨V, hv, hr, ha⟩
  apply sub_le_iff_le_add.mpr
  refine csInf_le ⟨0, fun _ h => HeatDomain.bound_nonneg h⟩ ⟨V, hv, hr, ?_⟩
  intro u hu
  have htest := hv hu
  have hi : Integrable (fun x => u x ^ 2) :=
    (show Continuous (fun x => u x ^ 2) from htest.1.continuous.pow 2).integrable_of_hasCompactSupport
      (htest.2.1.comp_left (g := fun z : ℝ => z ^ 2) (by norm_num))
  have hcost : (∫ x in F, U x * u x ^ 2) ≤ M * HeatDomain.mass u := by
    rw [HeatDomain.mass, ← integral_const_mul]
    refine le_trans ?_ (setIntegral_le_integral (s := F) (hi.const_mul M)
      (Eventually.of_forall fun x => mul_nonneg hM (sq_nonneg (u x))))
    apply integral_mono_ae _ (hi.const_mul M).integrableOn
    · exact hU.2.mono fun _ h => mul_le_mul_of_nonneg_right h.2 (sq_nonneg _)
    · refine (hi.const_mul M).integrableOn.mono' (hU.1.mul hi.integrableOn.aestronglyMeasurable) ?_
      filter_upwards [hU.2] with x hx
      rw [Real.norm_of_nonneg (mul_nonneg hx.1 (sq_nonneg (u x)))]
      exact mul_le_mul_of_nonneg_right hx.2 (sq_nonneg _)
  rw [add_mul]
  linarith [ha u hu]

theorem potentialEigenvalue_comparison (hd : 1 ≤ d) (ho : IsOpen F) (hne : F.Nonempty)
    (hM : 0 ≤ M) (hU : Potential F U M) (k : ℕ) :
    HeatDomain.eigenvalue F k - M ≤ potentialEigenvalue F U k :=
  le_csInf (upperBounds_nonempty hd ho hne hU k) (eigenvalue_lower_bound hM hU k)

theorem finite_closed (hd : 1 ≤ d) (ho : IsOpen F) (hb : Bornology.IsBounded F)
    (hne : F.Nonempty) (E : ℝ) : {k | HeatDomain.eigenvalue F k ≤ E}.Finite := by
  obtain ⟨n, hn⟩ := ((HeatDomain.eigenvalue_atTop hd ho hne hb.measure_lt_top.ne
    ).eventually_gt_atTop E).exists_forall_of_atTop
  exact (finite_Iio n).subset fun k (hk : HeatDomain.eigenvalue F k ≤ E) =>
    lt_of_not_ge fun h => (hn k h).not_ge hk

theorem potentialCount_le (hd : 1 ≤ d) (ho : IsOpen F) (hb : Bornology.IsBounded F)
    (hM : 0 ≤ M) (hU : Potential F U M) (E : ℝ) : potentialCount F E U ≤ N F (E + M) := by
  by_cases he : F = ∅
  · simp [potentialCount, N, HeatDomain.count, he]
  have hn := Set.ne_empty_iff_nonempty.mp he
  rw [potentialCount, N, HeatDomain.count, ite_eq_right he, ite_eq_right he]
  refine Nat.cast_le.mpr (Set.ncard_le_ncard ?_ (finite_closed hd ho hb hn _))
  intro k hk
  exact sub_le_iff_le_add.mp ((potentialEigenvalue_comparison hd ho hn hM hU k).trans hk)

def heatConstant (d : ℕ) (M : ℝ) :=
  Real.exp (1 + M) * (4 * Real.pi) ^ (-(d : ℝ) / 2)

theorem free_heat_bound (hd : 1 ≤ d) (ho : IsOpen F) (hb : Bornology.IsBounded F)
    (hM : 0 ≤ M) (hU : Potential F U M) :
    potentialCount F 1 U ≤ heatConstant d M * vol F := by
  refine (potentialCount_le hd ho hb hM hU _).trans
    ((HeatDomain.count_le hd ho hb.measure_lt_top.ne one_pos _).trans ?_)
  simpa [heatConstant, vol, mul_assoc] using
    mul_le_mul_of_nonneg_left (HeatDomain.heatTrace_le hd ho hb.measure_lt_top.ne one_pos)
      (Real.exp_pos (1 + M)).le

theorem loss_ge_zero (F : Set (X d)) : 0 ≤ loss F := by
  refine le_csInf ⟨_, 0, (HeatDomain.testFunctions F).zero_mem, rfl⟩ ?_
  rintro _ ⟨v, _, rfl⟩
  exact add_nonneg (integral_nonneg fun _ => sq_nonneg _)
    (mul_nonneg zero_le_one (integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))

theorem loss_le_volume (F : Set (X d)) : loss F ≤ vol F := by
  refine le_trans (csInf_le ?_ (show HeatDomain.cost F 1 0 ∈
    HeatDomain.cost F 1 '' (HeatDomain.testFunctions F : Set (X d → ℝ)) from
    ⟨0, (HeatDomain.testFunctions F).zero_mem, rfl⟩)) ?_
  · refine ⟨0, ?_⟩
    rintro _ ⟨v, _, rfl⟩
    exact add_nonneg (integral_nonneg fun _ => sq_nonneg _)
      (mul_nonneg zero_le_one (integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))
  · simp [HeatDomain.cost, HeatDomain.energy, vol, Measure.real]

theorem time_comparison (F : Set (X d)) {s : ℝ} (hs : 0 ≤ s) :
    HeatDomain.loss F s ≤ (1 + s) * loss F := by
  have hp : 0 < 1 + s := by positivity
  rw [← div_le_iff₀' hp]
  refine le_csInf ⟨_, 0, (HeatDomain.testFunctions F).zero_mem, rfl⟩ ?_
  rintro _ ⟨v, hv, rfl⟩
  apply (div_le_iff₀' hp).mpr
  refine le_trans (csInf_le ?_ (show HeatDomain.cost F s v ∈
    HeatDomain.cost F s '' (HeatDomain.testFunctions F : Set (X d → ℝ)) from ⟨v, hv, rfl⟩)) ?_
  · refine ⟨0, ?_⟩
    rintro _ ⟨u, _, rfl⟩
    exact add_nonneg (integral_nonneg fun _ => sq_nonneg _)
      (mul_nonneg hs (integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))
  · have he : 0 ≤ HeatDomain.energy v :=
      integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hi : 0 ≤ ∫ x in F, (1 - v x) ^ 2 := integral_nonneg fun _ => sq_nonneg _
    unfold HeatDomain.cost
    nlinarith

def strictCount (F : Set (X d)) (E : ℝ) : ℕ :=
  if F = ∅ then 0 else {k | HeatDomain.eigenvalue F k < E}.ncard

/-- Strict count bound from Theorem 8.1 of the paper on Riesz means, proved in Companion. -/
def H81 : Prop :=
  ∀ {d : ℕ}, 1 ≤ d → ∀ {F : Set (X d)}, (IsOpen F ∧ 0 < volume F ∧ volume F < ⊤) →
    ∀ {k : ℝ}, 0 < k →
      L d * vol F * k ^ d - strictCount F (k ^ 2) ≤
        32 * L d * k ^ d * HeatDomain.loss F (((d : ℝ) + 2 * 1) / (12 * k ^ 2))

theorem L_positive (d : ℕ) : 0 < L d := by
  unfold L Weyl
  positivity

/-- This slightly enlarged coefficient covers both the missing volume and the loss. -/
def lowerCost (d : ℕ) : ℝ := 32 * L d * (1 + ((d : ℝ) + 2) / 12)

theorem lowerCost_ge (d : ℕ) : L d ≤ lowerCost d := by
  have hl := L_positive d
  unfold lowerCost
  nlinarith [mul_nonneg hl.le (Nat.cast_nonneg (α := ℝ) d)]

theorem lower_closed (h : H81) (hd : 1 ≤ d) (ho : IsOpen F) (hb : Bornology.IsBounded F) :
    L d * vol F - N F 1 ≤ lowerCost d * loss F := by
  have hl := L_positive d
  by_cases he : F = ∅
  · have hn := mul_nonneg (hl.le.trans (lowerCost_ge d)) (loss_ge_zero F)
    simpa [he, N, vol, HeatDomain.count] using hn
  have hn := Set.ne_empty_iff_nonempty.mp he
  have hstrict : (strictCount F 1 : ℝ) ≤ N F 1 := by
    rw [strictCount, N, HeatDomain.count, ite_eq_right he, ite_eq_right he]
    exact Nat.cast_le.mpr (Set.ncard_le_ncard
      (fun k (hk : HeatDomain.eigenvalue F k < 1) => hk.le) (finite_closed hd ho hb hn 1))
  have hh := h hd ⟨ho, ho.measure_pos volume hn, hb.measure_lt_top⟩ one_pos
  simp only [one_pow, mul_one] at hh
  calc
    _ ≤ L d * vol F - strictCount F 1 := sub_le_sub_left hstrict _
    _ ≤ _ := hh.trans ((mul_le_mul_of_nonneg_left
      (time_comparison F (by positivity)) (by positivity)).trans_eq (mul_assoc _ _ _).symm)

end Packing.Stability
