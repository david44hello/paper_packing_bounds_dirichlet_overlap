-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Packing.Core
public import Packing.PeriodicExamples.Moving
public import Packing.PeriodicExamples.Boundary
public import Packing.PeriodicExamples.Planar
public import Packing.PeriodicExamples.EndEffect

@[expose] public noncomputable section
open MeasureTheory Bornology Filter Set Topology
open scoped Pointwise
namespace Packing.Periodic

/-- For every positive number of representatives in a cylinder, take precisely the labelled
copies contained in each box. Both limits are along real side lengths tending to infinity.
For a bounded nonempty open tile and a base of positive finite volume, the collections
have positive volume eventually. With one representative the limiting overlap bounds
every finite overlap for a collection of positive volume. -/
theorem periodic_limits {n r m : ℕ} {U : Set (X (n+r))} {B : Set (X n)}
    {P : Fin m → Set (X (n+r))} (b : Basis r) (hm : 0 < m) (hB : 0 < vol B)
    (ho : IsOpen U) (hb : IsBounded U) (hn : U.Nonempty) (hP : copies U (cylinder B r) P) :
    ∃ S : ℝ → Finset (Label m b),
      (∀ R p, p ∈ S R ↔ copyAt P b p ⊆ productBox B r R) ∧
      (∀ R, copies U (productBox B r R) (family P (S R))) ∧
      Tendsto (fun R => ((S R).card : ℝ) * vol U / (R^r * vol B)) atTop
        (𝓝 ((m : ℝ) * vol U / (covol b * vol B))) ∧
      Tendsto (fun R => overlap (family P (S R)) ⊥) atTop (𝓝 (overlap P (periods n b))) ∧
      (∀ᶠ R in atTop, 0 < totVol (family P (S R))) ∧
      (m = 1 → ∀ R, 0 < totVol (family P (S R)) → overlap (family P (S R)) ⊥ ≤ overlap P (periods n b)) := by
  obtain ⟨c,h⟩ := exists_motif ho hb hn hP
  refine ⟨fun R => contained B P b R c,h.mem_contained b,
    fun _ => h.copies_of_subset (Finset.Subset.refl _),h.density_limit b,h.overlap_limit b hm,?_,?_⟩
  · have hp : 0 < density U B m b :=
      div_pos (mul_pos (by exact_mod_cast hm) (vol_pos ho hb hn)) (mul_pos (covol_pos b) hB)
    filter_upwards [(h.density_limit b).eventually (lt_mem_nhds hp),
      eventually_gt_atTop (0:ℝ)] with R hR hpos
    have hP' : copies U (productBox B r R) (family P (contained B P b R c)) :=
      h.copies_of_subset (Finset.Subset.refl _)
    rw [hP'.total ho]
    simpa only [zero_mul] using (lt_div_iff₀ (mul_pos (pow_pos hpos r) hB)).mp hR
  intro he
  subst m
  exact fun _ _ => h.single_overlap _

open Boxes
open scoped Function

/-- Distinct labels for the edge lattice always give disjoint sets. -/
theorem moving_disjoint {m : ℕ} {b v : ℝ} {U : Set (X (m+1))} {A : Frame m} {D : Sides m b}
    (h : Layout U v A D) (s : Finset (Label 1 (edges D))) :
    Pairwise (Disjoint on family (fun _ : Fin 1 => aligned A U) s) := by
  intro i j hij
  apply disjoint_left.mpr
  intro x hxi hxj
  let P := fun _ : Fin 1 => aligned A U
  have ha : x ∈ affected (family P s) ⊥ i :=
    ⟨hxi,j,0,zero_mem _,Or.inl (Ne.symm hij),by simpa [shift] using hxj⟩
  obtain ⟨hx,k,_,⟨z,rfl⟩,hne,hy⟩ := affected_subset_shift P s i ha
  have hz : z ≠ 0 := by
    intro hz
    exact hne.elim (fun hn => hn (Subsingleton.elim _ _)) (fun hn => hn (by rw [hz,map_zero]))
  exact disjoint_left.mp (edges_disjoint h hz) hx hy

/-- The disjoint finite configurations in the chosen frame exist at every filling,
with no lower bound of one half needed for the geometric limit. -/
theorem moving_limits {m : ℕ} {b v : ℝ} {U : Set (X (m+1))} {A : Frame m} {D : Sides m b}
    (h : Layout U v A D) :
    let P := fun _ : Fin 1 => aligned A U
    ∃ S : ℝ → Finset (Label 1 (edges D)),
      (∀ R p, p ∈ S R ↔ copyAt P (edges D) p ⊆ productBox (base A U) m R) ∧
      (∀ R, copies (aligned A U) (productBox (base A U) m R) (family P (S R)) ∧
        Pairwise (Disjoint on family P (S R))) ∧
      Tendsto (fun R => ((S R).card : ℝ) * vol U / (R^m * axial A U)) atTop
        (𝓝 (vol U / (axial A U * D.size))) := by
  let P := fun _ : Fin 1 => aligned A U
  have hP : copies (aligned A U) (cylinder (base A U) m) P :=
    fun _ => ⟨subset_cylinder _,IsometryEquiv.refl _,(image_id _).symm⟩
  obtain ⟨S,hS,hc,ht,_⟩ := periodic_limits (U := aligned A U) (edges D) (by decide : 0 < 1)
    (by rw [base_vol A h.op]; exact axial_pos A h.op h.bd h.ne)
    ((orient A).symm.toHomeomorph.isOpenMap _ h.op)
    ((orient A).symm.toContinuousLinearEquiv.toContinuousLinearMap.lipschitzWith.isBounded_image h.bd)
    (h.ne.image _) hP
  refine ⟨S,hS,fun R => ⟨hc R,moving_disjoint h _⟩,?_⟩
  have hv : vol (aligned A U) = vol U := by
    have he : aligned A U = (orient A) ⁻¹' U := Set.ext fun _ => mem_aligned
    rw [he,vol,(orient A).measurePreserving.measure_preimage h.op.measurableSet.nullMeasurableSet]
    rfl
  simpa only [hv,base_vol A h.op,edges_covol,Nat.cast_one,one_mul,mul_comm D.size] using ht

end Packing.Periodic
