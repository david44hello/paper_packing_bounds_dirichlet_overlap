-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Complete the test tensors in the Sobolev norm to preserve zero boundary values.
module
public import Packing.Core
public import Packing.Base
public import Packing.ProductLimit.Tensor

@[expose] public noncomputable section
open MeasureTheory Bornology Filter Set Topology
open scoped RealInnerProductSpace ContDiff
open InnerProductSpace Laplacian
namespace Packing.ProductLimit
open Classical TauCeti TauCeti.PDE
open HeatDomain (testFunctions eigenvalue mass energy embedTestsW)

variable {n r d : ℕ} {B : Set (X n)} {R : ℝ} {U : Set (X d)}

theorem approximate (ho : IsOpen U) (u : Form ho) :
    ∃ f : ℕ → testFunctions U, Tendsto (fun m => embedTestsW ho 2 (f m)) atTop (𝓝 u) := by
  obtain ⟨v,hv,ht⟩ := mem_closure_iff_seq_limit.mp (HeatDomain.embedTestsW_dense ho 2 u)
  choose f hf using hv
  exact ⟨f, by simpa only [hf] using ht⟩

theorem cauchy_of_estimate {Y Z A : Type} [NormedAddCommGroup Y] [NormedAddCommGroup Z]
    [NormedAddCommGroup A] {f : ℕ → Y} {g : ℕ → Z} {a : ℕ → A} {u : Y} {v : Z}
    (hf : Tendsto f atTop (𝓝 u)) (hg : Tendsto g atTop (𝓝 v))
    (h : ∀ i j, ‖a i - a j‖ ≤ ‖f i - f j‖ * ‖g i‖ + ‖f j‖ * ‖g i - g j‖) :
    CauchySeq a := by
  have h₁ : Tendsto (@Prod.fst ℕ ℕ) atTop atTop := by rw [← prod_atTop_atTop_eq]; exact tendsto_fst
  have h₂ : Tendsto (@Prod.snd ℕ ℕ) atTop atTop := by rw [← prod_atTop_atTop_eq]; exact tendsto_snd
  have ht : Tendsto (fun p : ℕ × ℕ =>
      ‖f p.1 - f p.2‖ * ‖g p.1‖ + ‖f p.2‖ * ‖g p.1 - g p.2‖) atTop (𝓝 0) := by
    simpa only [sub_self, norm_zero, zero_mul, mul_zero, add_zero, Function.comp_apply] using
      (((hf.comp h₁).sub (hf.comp h₂)).norm.mul (hg.comp h₁).norm).add
        ((hf.comp h₂).norm.mul ((hg.comp h₁).sub (hg.comp h₂)).norm)
  refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
  obtain ⟨N,hN⟩ := eventually_atTop_prod_self'.mp (ht.eventually (gt_mem_nhds hε))
  exact ⟨N, fun i hi j hj => by rw [dist_eq_norm]; exact (h i j).trans_lt (hN i hi j hj)⟩

theorem tensor_sub (f f' : testFunctions B) (g g' : testFunctions (cube r R)) :
    tensor f g - tensor f' g' = tensor (f-f') g + tensor f' (g-g') := by
  apply Subtype.ext
  funext z
  change f.val (splitX n r z).1 * g.val (splitX n r z).2 -
    f'.val (splitX n r z).1 * g'.val (splitX n r z).2 =
    (f.val (splitX n r z).1 - f'.val (splitX n r z).1) * g.val (splitX n r z).2 +
    f'.val (splitX n r z).1 * (g.val (splitX n r z).2 - g'.val (splitX n r z).2)
  ring

theorem paired_tendsto (ho : IsOpen B) {b : ℕ → H B} {c : ℕ → H (cube r R)}
    {x : H B} {y : H (cube r R)} (hb : Tendsto b atTop (𝓝 x)) (hc : Tendsto c atTop (𝓝 y)) :
    Tendsto (fun m => paired ho (b m) (c m)) atTop (𝓝 (paired ho x y)) := by
  let T : H B →L[ℝ] H (cube r R) →L[ℝ] Lp ℝ 2 (boxMeasure B r R) := Lp.prodMulL ℝ
  have hm : Continuous (fun z : H B × H (cube r R) => T z.1 z.2) :=
    (T.continuous.comp continuous_fst).clm_apply continuous_snd
  have ht := hm.continuousAt.tendsto.comp (hb.prodMk_nhds hc)
  have hl := (pull ho r R).continuous.continuousAt.tendsto.comp ht
  simpa only [Function.comp_def, T, Lp.prodMulL_apply, paired] using hl

/-- Products of H¹₀ functions are H¹₀ on the product. The graph norm bound on
test tensors makes the approximants Cauchy without any boundary assumptions. -/
theorem paired_inForm (ho : IsOpen B) (hb : IsBounded B) (b : HilbertBasis ℕ ℝ (H B))
    (c : HilbertBasis ℕ ℝ (H (cube r R))) {a t : ℕ → ℝ}
    (ha : ∀ i, Green B (b i) (a i)) (ht : ∀ i, Green (cube r R) (c i) (t i))
    {x : H B} {y : H (cube r R)} (hx : InForm ho x) (hy : InForm (cube_open r R) y) :
    InForm (box_open r ho R) (paired ho x y) := by
  obtain ⟨u,rfl⟩ := hx
  obtain ⟨v,rfl⟩ := hy
  obtain ⟨f,hf⟩ := approximate ho u
  obtain ⟨g,hg⟩ := approximate (cube_open r R) v
  let w := fun i => embedTestsW (box_open r ho R) 2 (tensor (f i) (g i))
  have hc : CauchySeq w := by
    refine cauchy_of_estimate (a := w) (u := u) (v := v) hf hg ?_
    intro i j
    unfold w
    rw [← map_sub, tensor_sub, map_add, ← map_sub, ← map_sub]
    exact (norm_add_le _ _).trans (add_le_add (tensor_norm ho hb b c ha ht _ _)
      (tensor_norm ho hb b c ha ht _ _))
  obtain ⟨z,hz⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨z,tendsto_nhds_unique (W1p0.valueL.continuous.continuousAt.tendsto.comp hz) ?_⟩
  refine (paired_tendsto ho (W1p0.valueL.continuous.continuousAt.tendsto.comp hf)
    (W1p0.valueL.continuous.continuousAt.tendsto.comp hg)).congr' (Eventually.of_forall fun i => ?_)
  exact (tensor_value ho (f i) (g i)).symm

end Packing.ProductLimit
