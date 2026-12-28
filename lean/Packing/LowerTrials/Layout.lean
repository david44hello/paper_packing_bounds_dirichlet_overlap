-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Apply the common tiling to the full cell and control distances to transported centers.
module
public import Packing.Core
public import Packing.LowerTrials.Density
public import Packing.Isometries
public import Packing.RepeatedTrials.Tiling

@[expose] public noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace Packing.LowerTrials
open Filler
variable {d n K J a : ℕ} {R t γ b A C : ℝ} {Z : Cell d}

/-- Tile a period cube by copies of the open cell. The count uses the
volume identity, so no boundary convention is needed in the construction. -/
theorem layout (hZ : Z.Local A b) (R₀ : ℝ) :
    ∃ R : ℝ, R₀ ≤ R ∧ 0 < R ∧ ∃ n : ℕ, 0 < n ∧ R^d = n * vol Z.Q ∧
      Nonempty (Places Z R n) := by
  obtain ⟨s,hs,φ,hQ⟩ := hZ.cube
  have ho : IsOpen Z.Q := hQ.symm ▸ φ.toHomeomorph.isOpenMap _ (cube_open d s)
  have hp : 0 < vol Z.Q := by
    rw [hQ,motion_vol φ (cube_open d s),cube_vol d hs]
    positivity
  have hh : Stability.Enclosed Z.Q Z.Q := ⟨ho,ho,hZ.bounded,Subset.rfl,hp⟩
  obtain ⟨R,⟨hr,n,⟨T⟩⟩,hR₀⟩ :=
    ((RepeatedTrials.tiles hh hZ.cube).and_eventually (Filter.eventually_ge_atTop R₀)).exists
  exact ⟨R,hR₀,hr,n,T.nonempty,T.vol_eq,⟨⟨T.move,T.inside,T.disjoint⟩⟩⟩

variable {P : Places Z R n}

theorem within (P : Places Z R n) {U : Set (X d)} (hu : U ⊆ Z.Q) :
    P.set U ⊆ cube d R :=
  iUnion_subset fun i => (image_mono hu).trans (P.inside i)

theorem separate (P : Places Z R n) (hz : Z.Local A b) :
    Disjoint (P.set Z.U) (P.set Z.G) := by
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨i,u,hu,rfl⟩ := mem_iUnion.mp hx
  obtain ⟨j,v,hv,he⟩ := mem_iUnion.mp hy
  by_cases hij : i = j
  · subst j
    exact disjoint_left.mp hz.disjoint hu ((P.move i).injective he ▸ hv)
  exact disjoint_left.mp (P.disjoint hij) (mem_image_of_mem _ (hz.inner hu))
    ⟨v,hz.sub hv,he⟩

def sideFactor (d : ℕ) : ℝ := 3 * (Real.sqrt d + 1)

theorem corner_dist (hb : 1 ≤ b) {x c : X d} (hc : ∀ j, |x j - c j| ≤ b/2) :
    3 * dist x c ≤ sideFactor d * b := by
  have hp : 0 < b := by linarith
  have hh : dist x c ≤ Real.sqrt d * b := by
    rw [dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow,
      Real.sq_sqrt (by positivity), EuclideanSpace.real_norm_sq_eq]
    have he (j : Fin d) : ((x-c) j)^2 ≤ b^2 := by
      change (x j - c j)^2 ≤ _
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (by linarith [hc j]) 2
    simpa using Finset.sum_le_sum (s := Finset.univ) fun j _ => he j
  unfold sideFactor
  linarith

/-- A precise representative on one cell, extended by zero. -/
theorem representative (hZ : Z.Local A b) (hA : 0 ≤ A) (hb : 1 ≤ b) :
    ∃ W : Density d A, Function.support W.val ⊆ Z.U ∧
      W.val =ᵐ[volume.restrict Z.U] Z.W := by
  let w := hZ.measurable.mk Z.W
  let v := fun x => max 0 (min (w x) A)
  have hm : Measurable v :=
    measurable_const.max (hZ.measurable.measurable_mk.min measurable_const)
  have he : IntegrableOn v Z.U := by
    let _ : IsFiniteMeasure (volume.restrict Z.U) :=
      ⟨by rw [Measure.restrict_apply_univ]
          exact (hZ.bounded.subset hZ.inner).measure_lt_top⟩
    refine (integrable_const A).mono' hm.aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (show 0 ≤ v x from le_max_left _ _)]
    exact max_le hA (min_le_right _ _)
  let W : Density d A := {
    val := Z.U.indicator v
    meas := hm.indicator hZ.op.measurableSet
    nonneg := fun x => indicator_nonneg (fun _ _ => le_max_left _ _) x
    bound := fun x => by
      by_cases hx : x ∈ Z.U
      · rw [indicator_of_mem hx]; exact max_le hA (min_le_right _ _)
      rwa [indicator_of_notMem hx]
    int := he.integrable_indicator hZ.op.measurableSet }
  refine ⟨W,support_indicator_subset,?_⟩
  filter_upwards [hZ.measurable.ae_eq_mk, hZ.potential, ae_restrict_mem hZ.op.measurableSet]
    with x hx hp hu
  have ht : Z.W x ≤ A := hp.2.trans (div_le_self hA (by nlinarith))
  change Z.U.indicator v x = Z.W x
  rw [indicator_of_mem hu]
  change max 0 (min (w x) A) = Z.W x
  rw [show w x = Z.W x from hx.symm, min_eq_left ht, max_eq_right hp.1]

end Packing.LowerTrials
