-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - The smooth two-way IMS identity and its one-step consequence for closed counts.
module
public import Packing.Core
public import Packing.Exterior.Forms

@[expose] public noncomputable section
open MeasureTheory Set Metric Filter Topology
open scoped ContDiff ENNReal
namespace Packing.Exterior
open Stability
variable {d : ℕ} {F G H : Set (X d)} {u θ U V T : X d → ℝ} {M B : ℝ}

def waveS (θ : X d → ℝ) := fun x => Real.sin (θ x)
def waveC (θ : X d → ℝ) := fun x => Real.cos (θ x)

def times (a : X d → ℝ) : (X d → ℝ) →ₗ[ℝ] (X d → ℝ) where
  toFun := fun u => a * u
  map_add' := fun _ _ => mul_add _ _ _
  map_smul' := fun _ _ => mul_smul_comm _ _ _

theorem times_test {a : X d → ℝ} (ha : ContDiff ℝ ∞ a)
    (hu : u ∈ HeatDomain.testFunctions F) (h : F ∩ tsupport a ⊆ G) :
    times a u ∈ HeatDomain.testFunctions G :=
  ⟨ha.mul hu.1, hu.2.1.mul_left,
    (subset_inter (tsupport_mul_subset_right.trans hu.2.2) tsupport_mul_subset_left).trans h⟩

theorem grad_split (hθ : ContDiff ℝ ∞ θ) (hu : ContDiff ℝ ∞ u) (x : X d) :
    gradSq (times (waveS θ) u) x + gradSq (times (waveC θ) u) x =
      gradSq u x + gradSq θ x * u x ^ 2 := by
  have hd := (hθ.differentiable (by simp) x).hasFDerivAt
  have hv := (hu.differentiable (by simp) x).hasFDerivAt
  have hs : fderiv ℝ (times (waveS θ) u) x = _ := (hd.sin.mul hv).fderiv
  have hc : fderiv ℝ (times (waveC θ) u) x = _ := (hd.cos.mul hv).fderiv
  simp only [gradSq, hs, hc, add_apply, smul_apply,
    smul_eq_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  linear_combination ((fderiv ℝ u x (EuclideanSpace.single i 1)) ^ 2 +
    (fderiv ℝ θ x (EuclideanSpace.single i 1)) ^ 2 * u x ^ 2) * Real.sin_sq_add_cos_sq (θ x)

theorem test_zero (hu : u ∈ HeatDomain.testFunctions F) {x : X d} (hx : x ∉ F) : u x = 0 :=
  image_eq_zero_of_notMem_tsupport (fun h => hx (hu.2.2 h))

theorem extend_cost (ho : IsOpen F) (hu : u ∈ HeatDomain.testFunctions F) (U : X d → ℝ) :
    (∫ x in F, U x * u x ^ 2) = ∫ x, U x * u x ^ 2 := by
  rw [← integral_indicator ho.measurableSet]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    by_cases hx : x ∈ F
    · rw [indicator_of_mem hx]
    · simp [indicator_of_notMem hx, test_zero hu hx]

private theorem mass_split (hu : u ∈ HeatDomain.testFunctions F) (hθ : ContDiff ℝ ∞ θ) :
    HeatDomain.mass (times (waveS θ) u) + HeatDomain.mass (times (waveC θ) u) =
      HeatDomain.mass u := by
  unfold HeatDomain.mass waveS waveC
  rw [← integral_add (int_sq (times_test hθ.sin hu inter_subset_left))
    (int_sq (times_test hθ.cos hu inter_subset_left))]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  change (Real.sin (θ x) * u x) ^ 2 + (Real.cos (θ x) * u x) ^ 2 = _
  rw [mul_pow, mul_pow, ← add_mul, Real.sin_sq_add_cos_sq, one_mul]

theorem ims_identity (ho : IsOpen F) (hg : IsOpen G) (hh : IsOpen H)
    (hu : u ∈ HeatDomain.testFunctions F) (hθ : ContDiff ℝ ∞ θ)
    (hl : times (waveS θ) u ∈ HeatDomain.testFunctions G)
    (hr : times (waveC θ) u ∈ HeatDomain.testFunctions H)
    (hU : Potential F U M) (hV : Potential G V B) (hT : Potential H T B)
    (hv : ∀ᵐ x ∂volume.restrict F, U x + gradSq θ x ≤ V x)
    (ht : ∀ᵐ x ∂volume.restrict F, U x + gradSq θ x ≤ T x) (E : ℝ) :
    form G V E (times (waveS θ) u) + form H T E (times (waveC θ) u) ≤ form F U E u := by
  let l := times (waveS θ) u
  let r := times (waveC θ) u
  have ic {S : Set (X d)} {f v : X d → ℝ} {C : ℝ} (hs : IsOpen S)
      (hf : Potential S f C) (hw : v ∈ HeatDomain.testFunctions S) :
      Integrable (fun x => f x * v x ^ 2) := by
    refine ((int_weight hf hw).integrable_indicator hs.measurableSet).congr ?_
    exact Eventually.of_forall fun x => by
      by_cases hx : x ∈ S
      · rw [indicator_of_mem hx]
      · simp [indicator_of_notMem hx, test_zero hw hx]
  have h :
      (∫ x, gradSq l x) + (∫ x, gradSq r x) + (∫ x, U x * u x ^ 2) ≤
        (∫ x, gradSq u x) + ((∫ x, V x * l x ^ 2) + (∫ x, T x * r x ^ 2)) := by
    have il : Integrable (gradSq l) := int_grad hl
    have ir : Integrable (gradSq r) := int_grad hr
    have iv : Integrable (fun x => V x * l x ^ 2) := ic hg hV hl
    have it : Integrable (fun x => T x * r x ^ 2) := ic hh hT hr
    have ilr : Integrable (fun x => gradSq l x + gradSq r x) := il.add ir
    have ivt : Integrable (fun x => V x * l x ^ 2 + T x * r x ^ 2) := iv.add it
    rw [← integral_add il ir, ← integral_add ilr (ic ho hU hu),
      ← integral_add iv it, ← integral_add (int_grad hu) ivt]
    refine integral_mono_ae (ilr.add (ic ho hU hu)) ((int_grad hu).add ivt) ?_
    filter_upwards [(ae_restrict_iff' ho.measurableSet).mp hv,
      (ae_restrict_iff' ho.measurableSet).mp ht] with x hx hy
    rw [show gradSq l x + gradSq r x = _ from grad_split hθ hu.1 x, add_assoc, ← add_mul, add_comm (gradSq θ x)]
    apply add_le_add_right
    change _ ≤ V x * (Real.sin (θ x) * u x) ^ 2 + T x * (Real.cos (θ x) * u x) ^ 2
    by_cases hf : x ∈ F
    · refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_right (hx hf) (sq_nonneg _))
        (mul_le_mul_of_nonneg_right (hy hf) (sq_nonneg _)))
      rw [← mul_add, mul_pow, mul_pow, ← add_mul, Real.sin_sq_add_cos_sq, one_mul]
    · simp [test_zero hu hf]
  unfold form
  rw [extend_cost hg hl, extend_cost hh hr, extend_cost ho hu, ← mass_split hu hθ, mul_add]
  change HeatDomain.energy l + HeatDomain.energy r + _ ≤ HeatDomain.energy u + _ at h
  dsimp [l,r] at h
  linarith only [h]

theorem ims_step (hd : 1 ≤ d) (ho : IsOpen F) (hg : IsOpen G) (hh : IsOpen H)
    (hgb : Bornology.IsBounded G) (hhb : Bornology.IsBounded H)
    (hθ : ContDiff ℝ ∞ θ)
    (hl : F ∩ tsupport (waveS θ) ⊆ G) (hr : F ∩ tsupport (waveC θ) ⊆ H)
    (hU : Potential F U M) (hB : 0 ≤ B) (hV : Potential G V B) (hT : Potential H T B)
    (hv : ∀ᵐ x ∂volume.restrict F, U x + gradSq θ x ≤ V x)
    (ht : ∀ᵐ x ∂volume.restrict F, U x + gradSq θ x ≤ T x) :
    potentialCount F 1 U ≤ potentialCount G 1 V + potentialCount H 1 T :=
  split_count hd ho hU hg hgb hh hhb hB hV hT (times (waveS θ)) (times (waveC θ))
    (fun _ hu => times_test hθ.sin hu hl) (fun _ hu => times_test hθ.cos hu hr)
    (form_quad hV) (fun E _ hu => ims_identity ho hg hh hu hθ
      (times_test hθ.sin hu hl) (times_test hθ.cos hu hr) hU hV hT hv ht E)

end Packing.Exterior
