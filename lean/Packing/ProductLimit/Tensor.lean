-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Prove the product formula for mass and energy on compact smooth tensors.
module
public import Packing.Core
public import Packing.Base
public import Packing.ProductLimit.Joint

@[expose] public noncomputable section
open MeasureTheory Bornology Filter Set Topology
open scoped RealInnerProductSpace ContDiff
open InnerProductSpace Laplacian
namespace Packing.ProductLimit
open Classical TauCeti TauCeti.PDE
open HeatDomain (testFunctions eigenvalue mass energy embedTestsW)

variable {n r d : ℕ} {B : Set (X n)} {R : ℝ}

def tensor (f : testFunctions B) (g : testFunctions (cube r R)) :
    testFunctions (productBox B r R) := by
  let u : X (n+r) → ℝ := fun z => f.val (splitX n r z).1 * g.val (splitX n r z).2
  have hc : IsCompact ((splitX n r) ⁻¹' (tsupport f.val ×ˢ tsupport g.val)) :=
    (splitX n r).toHomeomorph.isCompact_preimage.mpr (f.property.2.1.prod g.property.2.1)
  have h : tsupport u ⊆ (splitX n r) ⁻¹' (tsupport f.val ×ˢ tsupport g.val) := by
    refine closure_minimal ?_ hc.isClosed
    intro z hz
    have hn : f.val (splitX n r z).1 * g.val (splitX n r z).2 ≠ 0 := hz
    exact ⟨subset_tsupport _ (left_ne_zero_of_mul hn), subset_tsupport _ (right_ne_zero_of_mul hn)⟩
  exact ⟨u, (f.property.1.comp (splitX n r).contDiff.fst).mul
    (g.property.1.comp (splitX n r).contDiff.snd),
    hc.of_isClosed_subset (isClosed_tsupport _) h, fun z hz =>
      ⟨f.property.2.2 (h hz).1,g.property.2.2 (h hz).2⟩⟩

theorem tensor_value (ho : IsOpen B) (f : testFunctions B) (g : testFunctions (cube r R)) :
    value (box_open r ho R) (tensor f g) =
      paired ho (value ho f) (value (cube_open r R) g) := by
  let b := value ho f
  let c := value (cube_open r R) g
  have h₁ := (Measure.quasiMeasurePreserving_fst (μ := volume.restrict B)
    (ν := volume.restrict (cube r R))).tendsto_ae.eventually (value_ae ho f)
  have h₂ := (Measure.quasiMeasurePreserving_snd (μ := volume.restrict B)
    (ν := volume.restrict (cube r R))).tendsto_ae.eventually (value_ae (cube_open r R) g)
  have h : ⇑(Lp.prodMul b c) =ᵐ[boxMeasure B r R] fun z => f.val z.1 * g.val z.2 := by
    refine (Lp.coeFn_prodMul b c).trans ?_
    filter_upwards [h₁,h₂] with z hz hw
    exact congrArg₂ (· * ·) hz hw
  apply Lp.ext
  refine (value_ae _ _).trans (EventuallyEq.symm ?_)
  exact (Lp.coeFn_compMeasurePreservingₗᵢEquiv ℝ (split_restricted ho r R) (glue_restricted ho r R)
    (Eventually.of_forall (splitX n r).apply_symm_apply) (Lp.prodMul b c)).trans
    ((split_restricted ho r R).quasiMeasurePreserving.ae_eq_comp h)

theorem paired_inner (ho : IsOpen B) (b b' : H B) (c c' : H (cube r R)) :
    ⟪paired ho b c, paired ho b' c'⟫_ℝ = ⟪b,b'⟫_ℝ * ⟪c,c'⟫_ℝ := by
  rw [paired, paired, LinearIsometryEquiv.inner_map_map, Lp.inner_prodMul]

theorem tensor_mass (ho : IsOpen B) (f : testFunctions B) (g : testFunctions (cube r R)) :
    mass (tensor f g).val = mass f.val * mass g.val := by
  rw [value_mass (box_open r ho R), value_mass ho, value_mass (cube_open r R),
    ← real_inner_self_eq_norm_sq, tensor_value, paired_inner,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]

def jointBasis (ho : IsOpen B) (b : HilbertBasis ℕ ℝ (H B))
    (c : HilbertBasis ℕ ℝ (H (cube r R))) : HilbertBasis (ℕ × ℕ) ℝ (H (productBox B r R)) :=
  (b.prod c).mapₗᵢ (pull ho r R)

theorem joint_apply (ho : IsOpen B) (b : HilbertBasis ℕ ℝ (H B))
    (c : HilbertBasis ℕ ℝ (H (cube r R))) (i : ℕ × ℕ) :
    jointBasis ho b c i = paired ho (b i.1) (c i.2) := by
  simp [jointBasis, paired]

theorem mass_sum {U : Set (X d)} (ho : IsOpen U) (b : HilbertBasis ℕ ℝ (H U))
    (f : testFunctions U) :
    HasSum (fun i => ⟪b i,value ho f⟫_ℝ^2) (mass f.val) := by
  rw [value_mass ho]
  simpa only [Real.norm_eq_abs, sq_abs] using b.hasSum_norm_inner_sq (value ho f)

theorem tensor_energy (ho : IsOpen B) (hb : IsBounded B) (b : HilbertBasis ℕ ℝ (H B))
    (c : HilbertBasis ℕ ℝ (H (cube r R))) {a t : ℕ → ℝ}
    (ha : ∀ i, Green B (b i) (a i)) (ht : ∀ i, Green (cube r R) (c i) (t i))
    (f : testFunctions B) (g : testFunctions (cube r R)) :
    energy (tensor f g).val = energy f.val * mass g.val + mass f.val * energy g.val := by
  have h := expansion (box_open r ho R) (jointBasis ho b c) (w := fun i => a i.1 + t i.2)
    (fun i => by rw [joint_apply]; exact joint_green ho hb (ha i.1) (ht i.2)) (tensor f g)
  have h₁ := expansion ho b ha f
  have h₂ := mass_sum ho b f
  have h₃ := expansion (cube_open r R) c ht g
  have h₄ := mass_sum (cube_open r R) c g
  have hx := h₁.mul h₄ (summable_mul_of_summable_norm h₁.summable.norm h₄.summable.norm)
  have hy := h₂.mul h₃ (summable_mul_of_summable_norm h₂.summable.norm h₃.summable.norm)
  refine h.unique ((hx.add hy).congr_fun fun i => ?_)
  rw [joint_apply, tensor_value ho, paired_inner]
  ring

theorem tensor_norm (ho : IsOpen B) (hb : IsBounded B) (b : HilbertBasis ℕ ℝ (H B))
    (c : HilbertBasis ℕ ℝ (H (cube r R))) {a t : ℕ → ℝ}
    (ha : ∀ i, Green B (b i) (a i)) (ht : ∀ i, Green (cube r R) (c i) (t i))
    (f : testFunctions B) (g : testFunctions (cube r R)) :
    ‖embedTestsW (box_open r ho R) 2 (tensor f g)‖ ≤
      ‖embedTestsW ho 2 f‖ * ‖embedTestsW (cube_open r R) 2 g‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, HeatDomain.norm_embedTestsW_sq, HeatDomain.norm_embedTestsW_sq,
    HeatDomain.norm_embedTestsW_sq, tensor_mass ho, tensor_energy ho hb b c ha ht]
  have hpos {m : ℕ} (u : X m → ℝ) : 0 ≤ energy u :=
    integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith only [mul_nonneg (hpos f.val) (hpos g.val)]

end Packing.ProductLimit
