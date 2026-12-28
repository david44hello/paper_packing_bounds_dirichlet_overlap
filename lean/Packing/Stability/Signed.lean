-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Section 3. Finite trace cost and the estimate of Lemma 3.3.
module
public import Packing.Stability.Schur

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal Asymptotics
namespace Packing.Stability
open Classical
variable {d : ℕ} {F S : Set (X d)} {M : ℝ} {U : X d → ℝ}

def densityWeight (d : ℕ) (b x : ℝ) := weight d b |x| / |x|^2

def diagonalChange (d : ℕ) (b δ x : ℝ) :=
  (x - δ * weight d b |x|)⁻¹ - x⁻¹

/-- Data required from the finite truncation. Ranges are partitioned into
a bounded region I and its high-frequency complement J. -/
structure Columns {V : Submodule ℂ (Modes d)} {Q Q' : Modes d → ℝ} {j m n : ℕ}
    (p : Completions V Q Q' j m n) (R b δ B : ℝ) where
  I : Finset (Lattice d)
  J : Finset (Lattice d)
  Z : Lattice d → Output n
  away : ∀ i ∈ I ∪ J, b ≤ deviation (wave R i)
  gap : ∀ u, p.G u ≤ p.F u - ‖u‖^2 / 2 +
    ∑ i ∈ I ∪ J, diagonalChange d b δ (‖wave R i‖ ^ 2 - 1) * ‖inner ℂ u (Z i)‖ ^ 2
  tail : ∀ u, (∑ i ∈ J, densityWeight d b (‖wave R i‖ ^ 2 - 1) *
    ‖inner ℂ u (Z i)‖ ^ 2) ≤ ‖u‖^2 / 4
  low : (∑ i ∈ I, densityWeight d b (‖wave R i‖ ^ 2 - 1) * ‖Z i‖ ^ 2) ≤ B

theorem columns_bound {V : Submodule ℂ (Modes d)} {j m n : ℕ} {Q Q' : Modes d → ℝ}
    (p : Completions V Q Q' j m n) (hv : Negative Q V) (hz : Q 0 = 0) (hz' : Q' 0 = 0)
    {L B R b δ : ℝ} (hi : IndexLE Q' (fun x => x ∈ Set.univ) L)
    (hb : b ∈ Ioo (0 : ℝ) (1/8)) (hδ : δ ∈ Ioc (0 : ℝ) (1/2))
    (c : Columns p R b δ B) :
    (Module.finrank ℂ V : ℝ) ≤ L + 4 * (2 * δ * B) := by
  let w := fun i : Lattice d => densityWeight d b (‖wave R i‖ ^ 2 - 1)
  let D := fun i : Lattice d => diagonalChange d b δ (‖wave R i‖ ^ 2 - 1)
  have hw (i : Lattice d) (hi : i ∈ c.I ∪ c.J) : 0 ≤ w i :=
    div_nonneg (weight_bounds d hb (c.away i hi)).1.le (sq_nonneg _)
  have hδ' := hδ.1
  let q := fun u : Output n => 2 * δ * ∑ i ∈ c.I, w i * ‖inner ℂ u (c.Z i)‖^2
  refine compare_indices p hv hz hz' hi q ?_ ?_ ?_
  · intro u
    let f := fun i => w i * ‖inner ℂ u (c.Z i)‖^2
    have hn (i) (hi : i ∈ c.I ∪ c.J) : 0 ≤ f i :=
      mul_nonneg (hw i hi) (sq_nonneg _)
    have h1 : (∑ i ∈ c.I ∪ c.J, D i * ‖inner ℂ u (c.Z i)‖^2) ≤
        2 * δ * (∑ i ∈ c.I ∪ c.J, f i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi => ?_
      have h := (resolvent_difference (weight_bounds d hb (c.away i hi)) hδ).2
      dsimp only [D, f, diagonalChange, w, densityWeight]
      rw [← mul_assoc, ← mul_div_assoc]
      exact mul_le_mul_of_nonneg_right h (sq_nonneg _)
    have h2 : (∑ i ∈ c.I ∪ c.J, f i) ≤ (∑ i ∈ c.I, f i) + (∑ i ∈ c.J, f i) := by
      have h0 : 0 ≤ ∑ i ∈ c.I ∩ c.J, f i := Finset.sum_nonneg fun i h =>
        hn i (Finset.mem_union_left _ (Finset.mem_inter.mp h).1)
      rw [← Finset.sum_union_inter]
      exact le_add_of_nonneg_right h0
    have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2 * δ by positivity)
    have h4 := mul_le_mul_of_nonneg_left (c.tail u) (show 0 ≤ 2 * δ by positivity)
    have h5 := mul_le_mul_of_nonneg_right hδ.2 (sq_nonneg ‖u‖)
    have h6 := c.gap u
    change _ ≤ _ + 2 * δ * ∑ i ∈ c.I, f i
    change _ ≤ _ + (∑ i ∈ c.I ∪ c.J, D i * ‖inner ℂ u (c.Z i)‖^2) at h6
    change 2 * δ * (∑ i ∈ c.J, f i) ≤ _ at h4
    linarith only [h1,h3,h4,h5,h6]
  · intro a u
    dsimp only [q]
    rw [mul_left_comm (‖a‖ ^ 2)]
    conv_rhs => rhs; rw [Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_smul_left, norm_mul, RCLike.norm_conj, mul_pow, mul_left_comm]
  · intro s v h
    unfold q
    rw [← Finset.mul_sum, Finset.sum_comm]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ c.low) (by positivity)
    refine Finset.sum_le_sum fun i hi => ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (h.sum_inner_products_le (c.Z i))
      (hw i (Finset.mem_union_left _ hi))


/-- Finite-block construction and uniform column estimates of §3.3, proved in Blocks.
A bounds the cutoff columns, C the columns from the attractive field. -/
def BlockCosts (d : ℕ) (κ : Cutoffs) (A : ℝ) : Prop :=
  ∀ M : ℝ, 0 < M → ∃ C : ℝ, 0 < C ∧
  ∀ l b δ : ℝ, l ∈ Ioo (0 : ℝ) (1/8) → b ∈ Ioo (0 : ℝ) (1/8) → δ ∈ Ioc (0 : ℝ) (1/2) →
  ∀ᶠ R in atTop, ∀ f U : X d → ℝ, Potential (cube d R) f 1 → Potential (cube d R) U M →
  ∀ V, Negative (shiftedForm κ R l b δ f U) V → (∀ u ∈ V, retained R b u) →
    ∃ j m n : ℕ, ∃ p : Completions V (shiftedForm κ R l b δ f U)
        (fullForm κ R (l/2) f U) j m n,
      Nonempty (Columns p R b δ ((A * l * average R f + C * average R U) * R^d))

/-- Lemma 3.3. The smallness threshold for δ is independent of M, l and b. -/
def Signed (d : ℕ) (κ : Cutoffs) (a δ₀ : ℝ) : Prop :=
  ∀ M : ℝ, 0 < M → ∃ C : ℝ, 0 < C ∧
  ∀ l b δ ε : ℝ, l ∈ Ioo (0 : ℝ) (1/8) → b ∈ Ioo (0 : ℝ) (1/8) →
    δ ∈ Ioc (0 : ℝ) δ₀ → 0 < ε →
  ∀ᶠ R in atTop, ∀ f U : X d → ℝ, Potential (cube d R) f 1 → Potential (cube d R) U M →
    IndexLE (shiftedForm κ R l b δ f U) (retained R b)
      ((L d - a * l * average R f + C * average R U + ε) * R^d)

@[simp] theorem form_zero (κ : Cutoffs) (R l b δ : ℝ) (f U : X d → ℝ) :
    shiftedForm κ R l b δ f U 0 = 0 ∧ fullForm κ R l f U 0 = 0 := by
  simp [shiftedForm, fullForm, freeForm, weightForm, perturbation, potentialForm, average, poly]

theorem signed_of_costs {κ : Cutoffs} {a A : ℝ} (ha : 0 < a) (hA : 0 < A)
    (hfull : FullEstimate d κ a) (hblocks : BlockCosts d κ A) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ Signed d κ (a/4) δ₀ := by
  refine ⟨min (1/2) (a / (32*A)), by positivity, ?_⟩
  intro M hM
  obtain ⟨C,hC,h⟩ := hfull M hM
  obtain ⟨B,hB,h'⟩ := hblocks M hM
  refine ⟨C + 4*B, by positivity, ?_⟩
  intro l b δ ε hl hb hδ he
  have h₁ : δ ∈ Ioc (0 : ℝ) (1/2) := ⟨hδ.1,hδ.2.trans (min_le_left _ _)⟩
  have h₂ := (le_div_iff₀ (by positivity : 0 < 32*A)).mp (hδ.2.trans (min_le_right _ _))
  have hl' : l/2 ∈ Ioo (0 : ℝ) (1/8) := ⟨by linarith [hl.1], by linarith [hl.2]⟩
  filter_upwards [h (l/2) ε hl' he, h' l b δ hl hb h₁, eventually_gt_atTop 0] with R hR hR' hr
  intro f U hf hu V hV hv
  obtain ⟨j,m,n,p,⟨cols⟩⟩ := hR' f U hf hu V hV hv
  have hi := columns_bound p hV (form_zero κ R l b δ f U).1
    (form_zero κ R (l/2) b δ f U).2 (hR f U hf hu) hb h₁ cols
  have h3 := mul_le_mul_of_nonneg_right h₂ (mul_nonneg (mul_nonneg hl.1.le
    (mean_nonneg hr hf)) (pow_nonneg hr.le d))
  have h4 := mul_le_mul_of_nonneg_right h₁.2 (mul_nonneg (mul_nonneg hB.le
    (mean_nonneg hr hu)) (pow_nonneg hr.le d))
  linarith only [hi,h3,h4]

end Packing.Stability
