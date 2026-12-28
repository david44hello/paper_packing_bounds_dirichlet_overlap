-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Packing.Core

@[expose] public noncomputable section
namespace Packing

-- Version 0.10. Restriction of smooth tests to disjoint open pieces.

open MeasureTheory Set Filter
open scoped ContDiff Function Topology

variable {d m : ℕ} {ι : Type*}
variable {P : ι → Set (X d)} {u : X d → ℝ}

private theorem test_eventually_zero {x : X d} (hx : x ∉ tsupport u) :
    u =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
  have hc : IsClosed (tsupport u) := isClosed_closure
  filter_upwards [hc.isOpen_compl.mem_nhds hx] with y hy
  show u y = 0
  by_contra h
  exact hy (subset_closure (show y ∈ Function.support u from h))

private theorem test_indicator_eventuallyEq {V : Set (X d)} {x : X d}
    (hV : IsOpen V) (hx : x ∈ V) (v : X d → ℝ) :
    V.indicator v =ᶠ[𝓝 x] v := by
  filter_upwards [hV.mem_nhds hx] with y hy
  exact indicator_of_mem hy v

/-- The zero extension of a restriction has topological support in its piece. -/
theorem tsupport_indicator_test_subset
    (ho : ∀ i, IsOpen (P i)) (hd : Pairwise (Disjoint on P))
    (hu : u ∈ HeatDomain.testFunctions (⋃ i, P i)) (i : ι) :
    tsupport ((P i).indicator u) ⊆ tsupport u ∩ P i := by
  have hs : Function.support ((P i).indicator u) ⊆
      P i ∩ Function.support u := by
    intro x hx
    have hi : x ∈ P i := by
      by_contra hn
      exact hx (indicator_of_notMem hn u)
    exact ⟨hi, fun hz => hx ((indicator_of_mem hi u).trans hz)⟩
  intro x hx
  have hxu : x ∈ tsupport u :=
    closure_mono (hs.trans inter_subset_right) hx
  refine ⟨hxu, ?_⟩
  obtain ⟨j, hj⟩ := mem_iUnion.mp (hu.2.2 hxu)
  by_cases hij : i = j
  · simpa only [hij] using hj
  · have hsub : Function.support ((P i).indicator u) ⊆ (P j)ᶜ := by
      intro y hy
      exact disjoint_left.mp (hd hij) (hs hy).1
    have hxc : x ∈ (P j)ᶜ :=
      closure_minimal hsub (ho j).isClosed_compl hx
    exact (hxc hj).elim

/-- Restriction to an open piece, extended by zero, is a smooth compact test. -/
theorem indicator_mem_testFunctions
    (ho : ∀ i, IsOpen (P i)) (hd : Pairwise (Disjoint on P))
    (hu : u ∈ HeatDomain.testFunctions (⋃ i, P i)) (i : ι) :
    (P i).indicator u ∈ HeatDomain.testFunctions (P i) := by
  have hs := tsupport_indicator_test_subset ho hd hu i
  refine ⟨?_, ?_, hs.trans inter_subset_right⟩
  · refine contDiff_iff_contDiffAt.mpr fun x => ?_
    by_cases hx : x ∈ P i
    · exact hu.1.contDiffAt.congr_of_eventuallyEq
        (test_indicator_eventuallyEq (ho i) hx u)
    · have hz : ContDiff ℝ ∞ (fun _ : X d => (0 : ℝ)) := contDiff_const
      have hx' : x ∉ tsupport ((P i).indicator u) :=
        fun h => hx (hs h).2
      exact hz.contDiffAt.congr_of_eventuallyEq (test_eventually_zero hx')
  · have hc : IsCompact (tsupport u) := hu.2.1
    exact hc.of_isClosed_subset isClosed_closure (hs.trans inter_subset_left)

/-- The derivative of the zero extension is the zero extension of the derivative. -/
theorem fderiv_indicator_test
    (ho : ∀ i, IsOpen (P i)) (hd : Pairwise (Disjoint on P))
    (hu : u ∈ HeatDomain.testFunctions (⋃ i, P i)) (i : ι) :
    fderiv ℝ ((P i).indicator u) = (P i).indicator (fderiv ℝ u) := by
  funext x
  by_cases hx : x ∈ P i
  · rw [indicator_of_mem hx]
    exact (test_indicator_eventuallyEq (ho i) hx u).fderiv_eq
  · have hs := tsupport_indicator_test_subset ho hd hu i
    have hx' : x ∉ tsupport ((P i).indicator u) :=
      fun h => hx (hs h).2
    rw [indicator_of_notMem hx, (test_eventually_zero hx').fderiv_eq]
    simp

/-- Additivity for continuous densities depending on the value and first derivative
and vanishing when both arguments vanish. -/
private theorem test_density_integral_eq_sum [Fintype ι]
    (ho : ∀ i, IsOpen (P i)) (hd : Pairwise (Disjoint on P))
    (hu : u ∈ HeatDomain.testFunctions (⋃ i, P i))
    (G : ℝ → (X d →L[ℝ] ℝ) → ℝ)
    (hG0 : G 0 0 = 0)
    (hGc : ∀ v : X d → ℝ, ContDiff ℝ ∞ v →
      Continuous (fun x => G (v x) (fderiv ℝ v x))) :
    (∫ x, G (u x) (fderiv ℝ u x)) =
      ∑ i, ∫ x, G ((P i).indicator u x)
        (fderiv ℝ ((P i).indicator u) x) := by
  classical
  let T (v : X d → ℝ) (x : X d) := G (v x) (fderiv ℝ v x)
  have hzero {v : X d → ℝ} {x : X d} (hx : x ∉ tsupport v) :
      T v x = 0 := by
    have he := test_eventually_zero hx
    have hv : v x = 0 := he.eq_of_nhds
    dsimp only [T]
    rw [hv, he.fderiv_eq]
    simp [hG0]
  have hint (i : ι) : Integrable (T ((P i).indicator u)) := by
    let v := (P i).indicator u
    have hv : v ∈ HeatDomain.testFunctions (P i) :=
      indicator_mem_testFunctions ho hd hu i
    have hc : IsCompact (tsupport v) := hv.2.1
    have hs : Function.support (T v) ⊆ tsupport v := by
      intro x hx
      by_contra hn
      exact hx (hzero hn)
    have ht : tsupport (T v) ⊆ tsupport v :=
      closure_minimal hs isClosed_closure
    have hct : HasCompactSupport (T v) :=
      hc.of_isClosed_subset isClosed_closure ht
    exact (hGc v hv.1).integrable_of_hasCompactSupport hct
  have hsum (x : X d) :
      T u x = ∑ i, T ((P i).indicator u) x := by
    have hout (i : ι) (hi : x ∉ P i) :
        T ((P i).indicator u) x = 0 := by
      apply hzero
      exact fun h => hi ((tsupport_indicator_test_subset ho hd hu i) h).2
    by_cases hx : x ∈ ⋃ i, P i
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
      · dsimp only [T]
        rw [fderiv_indicator_test ho hd hu i,
          indicator_of_mem hi, indicator_of_mem hi]
      · intro j _ hji
        exact hout j (disjoint_left.mp (hd hji.symm) hi)
    · have hx' : x ∉ tsupport u := fun h => hx (hu.2.2 h)
      rw [hzero hx']
      symm
      exact Finset.sum_eq_zero fun i _ =>
        hout i (fun hi => hx (mem_iUnion.mpr ⟨i, hi⟩))
  change (∫ x, T u x) = ∑ i, ∫ x, T ((P i).indicator u) x
  rw [← integral_finsetSum]
  · exact integral_congr_ae (Filter.Eventually.of_forall hsum)
  · exact fun i _ => hint i

/-- The integral of a test is the sum of the integrals of its zero extensions. -/
theorem integral_eq_sum_integral_indicator [Fintype ι]
    (ho : ∀ i, IsOpen (P i)) (hd : Pairwise (Disjoint on P))
    (hu : u ∈ HeatDomain.testFunctions (⋃ i, P i)) :
    (∫ x, u x) = ∑ i, ∫ x, (P i).indicator u x :=
  test_density_integral_eq_sum ho hd hu
    (fun t _ => t) rfl (fun _ hv => hv.continuous)

/-- Squared mass is additive over the pieces. -/
theorem mass_eq_sum_mass_indicator [Fintype ι]
    (ho : ∀ i, IsOpen (P i)) (hd : Pairwise (Disjoint on P))
    (hu : u ∈ HeatDomain.testFunctions (⋃ i, P i)) :
    HeatDomain.mass u = ∑ i, HeatDomain.mass ((P i).indicator u) := by
  refine test_density_integral_eq_sum ho hd hu
    (fun t _ => t ^ 2) ?_ ?_
  · simp
  · intro v hv
    exact hv.continuous.pow 2

/-- Dirichlet energy is additive over the pieces. -/
theorem energy_eq_sum_energy_indicator [Fintype ι]
    (ho : ∀ i, IsOpen (P i)) (hd : Pairwise (Disjoint on P))
    (hu : u ∈ HeatDomain.testFunctions (⋃ i, P i)) :
    HeatDomain.energy u = ∑ i, HeatDomain.energy ((P i).indicator u) := by
  refine test_density_integral_eq_sum ho hd hu
    (fun _ A => ∑ k : Fin d, (A (EuclideanSpace.single k 1)) ^ 2) ?_ ?_
  · simp
  · intro v hv
    have hder : Continuous (fderiv ℝ v) := hv.continuous_fderiv (by simp)
    apply continuous_finsetSum
    intro k _
    exact (hder.clm_apply continuous_const).pow 2

/-- Restriction and additivity for the geometric decomposition in `Packing.pieces`. -/
theorem pieces.restrict_test {F : Set (X d)} {Q : Fin m → Set (X d)}
    {e : Fin m → X d} (hp : pieces F Q e)
    (hu : u ∈ HeatDomain.testFunctions F) :
    (∀ i, (Q i).indicator u ∈ HeatDomain.testFunctions (Q i)) ∧
    (∫ x, u x) = (∑ i, ∫ x, (Q i).indicator u x) ∧
    HeatDomain.energy u = ∑ i, HeatDomain.energy ((Q i).indicator u) := by
  obtain ⟨hop, hd, rfl⟩ := hp
  have ho : ∀ i, IsOpen (Q i) := fun i => (hop i).1
  exact ⟨indicator_mem_testFunctions ho hd hu,
    integral_eq_sum_integral_indicator ho hd hu,
    energy_eq_sum_energy_indicator ho hd hu⟩

end Packing
