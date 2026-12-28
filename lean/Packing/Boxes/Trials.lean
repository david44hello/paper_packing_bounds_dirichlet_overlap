-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Compact trial subspaces, common support margins and admissible representatives.
module
public import Packing.Core
public import Packing.Boxes.Geometry

@[expose] public noncomputable section
open MeasureTheory Set Bornology Filter
open scoped Pointwise ENNReal Topology
namespace Packing.Boxes
variable {m : ℕ} {U : Set (X (m+1))} {v b k : ℝ}

open HeatDomain Metric
variable {A : Frame m} {q : ℕ} {w ε : ℝ}

def Trials (U : Set (X (m+1))) (V : Submodule ℝ (X (m+1) → ℝ)) :=
  FiniteDimensional ℝ V ∧ V ≤ testFunctions U ∧
    ∀ u ∈ V, u ≠ 0 → energy u < mass u

lemma trials_of_strict (ho : IsOpen U) (hne : U.Nonempty)
    (hq : ∀ i < q, eigenvalue U i < 1) :
    ∃ V, Trials U V ∧ Module.finrank ℝ V = q := by
  cases q with
  | zero =>
    exact ⟨⊥, ⟨by infer_instance,bot_le,fun _ h hn => (hn (by simpa using h)).elim⟩,
      by simp⟩
  | succ i =>
    obtain ⟨a,⟨V,hV,hr,hE⟩,ha⟩ := exists_lt_of_csInf_lt
      (tests_available (by omega) ho hne i) (hq i (Nat.lt_succ_self _))
    refine ⟨V, ⟨Module.finite_of_finrank_pos (by rw [hr]; omega), hV,?_⟩, hr⟩
    intro u hu hn
    exact (hE u hu).trans_lt (mul_lt_of_lt_one_left (mass_pos (hV hu) hn) ha)

lemma Trials.compact {V} (h : Trials U V) :
    ∃ K : Set (X (m+1)), IsCompact K ∧ K ⊆ U ∧ ∀ u ∈ V, tsupport u ⊆ K := by
  let : FiniteDimensional ℝ V := h.1
  let e := Module.finBasis ℝ V
  let K := ⋃ i, tsupport (e i : X (m+1) → ℝ)
  have he (i) := h.2.1 (e i).property
  refine ⟨K,isCompact_iUnion fun i => (he i).2.1.isCompact,
    iUnion_subset fun i => (he i).2.2,?_⟩
  have ht : (⊤ : Submodule ℝ V) ≤ (testFunctions K).comap V.subtype := by
    rw [← e.span_eq, Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    exact ⟨(he i).1,(he i).2.1,subset_iUnion (fun j => tsupport (e j : X (m+1) → ℝ)) i⟩
  intro u hu
  have : u ∈ testFunctions K := ht (show (⟨u,hu⟩ : V) ∈ (⊤ : Submodule ℝ V) by simp)
  exact this.2.2

/-- All transverse projections of the supports over the closed interval have
a common positive margin in the chosen comparison section. -/
def Admissible (A : Frame m) (V : Submodule ℝ (X (m+1) → ℝ)) (a b : ℝ)
    (S : Set (X m)) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∀ u ∈ V, ∀ x ∈ Icc a b, ∀ y, coord A (x,y) ∈ tsupport u →
    ball y r ⊆ S

lemma Trials.margin {V} (h : Trials U V) (ho : IsOpen U) (A : Frame m) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a b : ℝ, b-a < δ → ∀ t ∈ Ioc a b,
      Admissible A V a b (slice A U t) := by
  obtain ⟨K,hK,hU,hsub⟩ := h.compact
  have hk : IsCompact (coord A ⁻¹' K) := by
    rw [← ContinuousLinearEquiv.image_symm_eq_preimage]
    exact hK.image (coord A).symm.continuous
  obtain ⟨δ,hδ,hδ'⟩ := hk.exists_thickening_subset_open
    (ho.preimage (coord A).continuous) (preimage_mono hU)
  refine ⟨δ,hδ,fun a b hab t ht => ⟨δ,hδ,?_⟩⟩
  intro u hu x hx y hy z hz
  apply hδ'
  refine mem_thickening_iff.mpr ⟨(x,y),hsub u hu hy,?_⟩
  rw [Prod.dist_eq,max_lt_iff]
  refine ⟨?_,hz⟩
  change dist t x < δ
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith [ht.1,ht.2,hx.1,hx.2]

/-- (A2.2) with the packet change costs from the same section. Intervals
within a coarse cell use a fixed list, the comparisons use convex slices.
The bound is for the dimension of a strict smooth trial space. -/
def TrialPhase (w ε : ℝ) (speed : Set (X m) → Finset (X m) → ℝ) : Prop :=
  ∀ (U : Set (X (m+1))), IsOpen U → IsBounded U → U.Nonempty →
    ∀ (A : Frame m) V, Trials U V →
    ∀ (a : ℕ → ℝ) (n N : ℕ) (d : ℝ), 0 < d →
    (∀ i, a i + N*d = a (i+1)) → heights A U ⊆ Ioo (a 0) (a n) →
    ∀ P : ℕ → Finset (X m),
    (∀ i, (P i : Set (X m)).Pairwise fun z y => 3*w ≤ dist z y) →
    ∀ y : ℕ → ℕ → ℝ,
    (∀ i j, j < N → Convex ℝ (slice A U (y i j)) ∧
      Admissible A V (a i + j*d) (a i + ↑(j+1:ℕ)*d)
      (slice A U (y i j))) →
    Real.pi * Module.finrank ℝ V ≤ ∑ i ∈ Finset.range n,
      ((∑ j ∈ Finset.range N, d * speed (slice A U (y i j)) (P i)) + 2*ε*(P i).card)

end Packing.Boxes
