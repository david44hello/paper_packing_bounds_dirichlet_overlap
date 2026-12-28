-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Packing.Core
public import Packing.PeriodicExamples.Limits

@[expose] public noncomputable section
open MeasureTheory Bornology Filter Set Topology
open scoped Pointwise
namespace Packing.Periodic

variable {n r m : ℕ} {U : Set (X (n+r))} {B : Set (X n)}
  {P : Fin m → Set (X (n+r))} {b : Basis r} {c R : ℝ} {s : Finset (Label m b)}

private theorem sequence_of_eventually {α ρ : ℝ} (b : Basis r)
    (P : Fin m → Set (X (n+r))) (s : ℝ → Finset (Label m b))
    (hc : ∀ R, copies U (productBox B r R) (family P (s R)))
    (ho : ∀ᶠ R : ℝ in atTop, overlap (family P (s R)) ⊥ ≤ α)
    (hd : Tendsto (fun R : ℝ => ((s R).card : ℝ) * vol U / (R^r * vol B)) atTop (𝓝 ρ)) :
    productDensity U B r ρ α := by
  obtain ⟨a,ha⟩ := eventually_atTop.mp (ho.and (eventually_gt_atTop 0))
  let R (j : ℕ) := (j : ℝ) + max a 0
  have hR (j : ℕ) : a ≤ R j := (le_max_left _ _).trans (le_add_of_nonneg_left (Nat.cast_nonneg _))
  have ht : Tendsto R atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right (le_max_right _ _))
      tendsto_natCast_atTop_atTop
  refine ⟨rfl,R,fun j => (s (R j)).card,fun j => (ha _ (hR j)).2,ht,?_,hd.comp ht⟩
  exact fun j => ⟨family P (s (R j)),hc _,fun _ => (ha _ (hR j)).1⟩

/-- Taking all contained copies works for every larger error allowance, and for error one. -/
theorem Motif.all_density (h : Motif U B P c) (b : Basis r) (hm : 0 < m)
    {α : ℝ} (hα : overlap P (periods n b) < α ∨ α = 1) :
    productDensity U B r (density U B m b) α := by
  refine sequence_of_eventually b P (fun R => contained B P b R c)
    (fun _ => h.copies_of_subset (Finset.Subset.refl _)) ?_ (h.density_limit b)
  rcases hα with hα | rfl
  · exact ((h.overlap_limit b hm).eventually (gt_mem_nhds hα)).mono fun _ hR => le_of_lt hR
  · filter_upwards with R
    apply overlap_le_one
    intro i
    rw [family,copyAt,shift_image]
    exact (IsometryEquiv.addRight _).isometry.lipschitzWith.isBounded_image
      (reps_bounded h.bd h.reps _)

/-- For one representative the full selection already works at the limiting fraction. -/
theorem Motif.single_density {P : Fin 1 → Set (X (n+r))} (h : Motif U B P c) (b : Basis r) :
    productDensity U B r (vol U / (covol b * vol B)) (overlap P (periods n b)) := by
  apply sequence_of_eventually b P (fun R => contained B P b R c)
    (fun _ => h.copies_of_subset (Finset.Subset.refl _))
    (Eventually.of_forall fun _ => h.single_overlap _)
  simpa [density] using h.density_limit b

/-- Retaining complete periods gives the exact periodic error bound at each size,
also for several representatives. The discarded boundary has vanishing relative size. -/
theorem Motif.block_density (h : Motif U B P c) (b : Basis r) :
    productDensity U B r (density U B m b) (overlap P (periods n b)) :=
  sequence_of_eventually b P (fun R => block m b R c)
    (fun R => h.copies_of_subset (h.block_subset b R))
    (Eventually.of_forall fun R => h.block_overlap b R c)
    (density_of_count (block_limit m b c) U B)

/-- The exact hypothesis for the product estimates, directly from the periodic copies. -/
theorem periodic_config (b : Basis r) (ho : IsOpen U) (hb : IsBounded U) (hn : U.Nonempty)
    (hBo : IsOpen B) (hBb : IsBounded B) (hBn : B.Nonempty) (hr : 1 ≤ r)
    (hP : copies U (cylinder B r) P) (hρ : density U B m b ∈ Icc (1/2 : ℝ) 2) :
    Config U B r (density U B m b) (overlap P (periods n b)) := by
  obtain ⟨_,h⟩ := exists_motif ho hb hn hP
  exact ⟨ho,hb,hn,hBo,hBb,hBn,hr,hρ,overlap_bounds (reps_bounded hb hP) _,h.block_density b⟩

/-- The actual projection onto the bounded factor. -/
def projection (n r : ℕ) (V : Set (X (n+r))) := Prod.fst '' (split n r '' V)

lemma projection_open (ho : IsOpen U) : IsOpen (projection n r U) :=
  isOpenMap_fst _ ((split n r).isOpenMap _ ho)

lemma projection_bd (hb : IsBounded U) : IsBounded (projection n r U) :=
  (ContinuousLinearMap.fst ℝ (X n) (X r)).lipschitzWith.isBounded_image
    ((split n r).toContinuousLinearMap.lipschitzWith.isBounded_image hb)

lemma projection_ne (hn : U.Nonempty) : (projection n r U).Nonempty :=
  (hn.image _).image _

lemma subset_cylinder (U : Set (X (n+r))) : U ⊆ cylinder (projection n r U) r :=
  fun _ hx => mem_image_of_mem _ (mem_image_of_mem _ hx)

def fraction (n : ℕ) (V : Set (X (n+r))) (b : Basis r) :=
  overlap (fun _ : Fin 1 => V) (periods n b)

/-- A rigid change of coordinates permits any choice of the free plane. The configuration
is a configuration of the original domain, with its volume in the numerator. -/
theorem projected_config {d : ℕ} (hd : n+r = d) {V : Set (X d)}
    (F : X d ≃ᵢ X (n+r)) (b : Basis r) (hr : 1 ≤ r)
    (ho : IsOpen V) (hb : IsBounded V) (hn : V.Nonempty)
    (hρ : vol V / (covol b * vol (projection n r (F '' V))) ∈ Icc (1/2 : ℝ) 2) :
    Config V (projection n r (F '' V)) r (vol V / (covol b * vol (projection n r (F '' V))))
      (fraction n (F '' V) b) := by
  subst d
  let Q : Fin 1 → Set (X (n+r)) := fun _ => F '' V
  have hQ : copies V (cylinder (projection n r (F '' V)) r) Q :=
    fun _ => ⟨subset_cylinder _, F,rfl⟩
  obtain ⟨_,h⟩ := exists_motif ho hb hn hQ
  exact ⟨ho,hb,hn,projection_open (F.toHomeomorph.isOpenMap _ ho),
    projection_bd (F.isometry.lipschitzWith.isBounded_image hb),projection_ne (hn.image _),
    hr,hρ,overlap_bounds (reps_bounded hb hQ) _,h.single_density b⟩

end Packing.Periodic
