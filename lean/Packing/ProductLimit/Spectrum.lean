-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Separate the finite product count and pass to the Riesz mean limit.
module
public import Packing.Core
public import Packing.Base
public import Packing.ProductLimit.Lattice
public import Packing.ProductLimit.Cube
public import Packing.ProductLimit.Separation

@[expose] public noncomputable section
open MeasureTheory Bornology Filter Set Topology
open scoped ENNReal
namespace Packing.ProductLimit
open Classical

open Real
open HeatDomain (eigenvalue)
variable {r n : ℕ} {R q : ℝ} {B : Set (X n)}

theorem count_reindex {d : ℕ} {U : Set (X d)} (hn : U.Nonempty) {α : Type}
    (e : ℕ ≃ α) (S : Finset α) (E : ℝ) (h : ∀ j, eigenvalue U j ≤ E ↔ e j ∈ S) :
    N U E = (S.card : ℝ) := by
  have hh : {j | eigenvalue U j ≤ E} = e ⁻¹' (↑S : Set α) := by
    ext j
    exact h j
  rw [N, HeatDomain.count, ite_eq_right hn.ne_empty, hh,
    ncard_preimage_of_injective_subset_range e.injective (by rw [e.surjective.range_eq]; simp),
    ncard_coe_finset]

theorem energy_iff {a t : ℝ} (hR : 0 < R) (ha : 0 ≤ a) (ht : 0 ≤ t) :
    (π * t / R)^2 ≤ a^2 ↔ t ≤ R*a / π := by
  rw [sq_le_sq, abs_of_nonneg (by positivity), abs_of_nonneg ha,
    div_le_iff₀ hR, le_div_iff₀ pi_pos, mul_comm π, mul_comm a]

theorem cube_count (hr : 1 ≤ r) (hq : 0 < q) (hR : 0 < R) :
    N (cube r R) (q^2) = modes r (R*q) := by
  obtain ⟨e,he⟩ := cube_spectrum hr R hR
  apply count_reindex (cube_nonempty r hR) e (lattice r (R*q/π))
  intro j
  rw [he, lattice_mem, energy_iff hR hq.le (norm_nonneg _)]

theorem cube_limit (hr : 1 ≤ r) (hq : 0 < q) :
    Tendsto (fun R : ℝ => N (cube r R) (q^2) / R^r) atTop (𝓝 (L r * q^r)) := by
  refine (modes_limit hr hq.le).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
  rw [cube_count hr hq hR]

/-- The finite separated sum. No regularity of ∂B is required. -/
theorem box_sum (hn : 1 ≤ n) (hr : 1 ≤ r)
    (ho : IsOpen B) (hb : IsBounded B) (hne : B.Nonempty) (q : ℝ) (hR : 0 < R) :
    N (productBox B r R) (q^2) =
      ∑ i ∈ (finite_spectrum hn ho hb hne (q^2)).toFinset,
        modes r (R * √(q^2 - eigenvalue B i)) := by
  obtain ⟨a,ha⟩ := product_spectrum hn hr B ho hb hne R hR
  obtain ⟨b,hb'⟩ := cube_spectrum hr R hR
  let e := a.trans (Equiv.prodCongr (Equiv.refl ℕ) b)
  let S := (finite_spectrum hn ho hb hne (q^2)).toFinset
  let T := fun i => ({i} : Finset ℕ) ×ˢ lattice r (R * √(q^2 - eigenvalue B i) / π)
  have hd : (S : Set ℕ).PairwiseDisjoint T := by
    intro i _ j _ hij
    refine Finset.disjoint_left.mpr ?_
    rintro ⟨k,u⟩ hk hl
    exact hij ((Finset.mem_singleton.mp (Finset.mem_product.mp hk).1).symm.trans
      (Finset.mem_singleton.mp (Finset.mem_product.mp hl).1))
  have he (j : ℕ) : eigenvalue (productBox B r R) j ≤ q^2 ↔ e j ∈ S.biUnion T := by
    rw [ha,hb']
    change _ ↔ ((a j).1, b (a j).2) ∈ S.biUnion T
    simp only [Finset.mem_biUnion, S, Set.Finite.mem_toFinset, mem_ofPred_eq, T,
      Finset.mem_product, Finset.mem_singleton, lattice_mem]
    trans eigenvalue B (a j).1 ≤ q^2 ∧
      ‖corner (b (a j).2)‖ ≤ R * √(q^2 - eigenvalue B (a j).1) / π
    swap
    · constructor
      · exact fun h => ⟨_, h.1, rfl, h.2⟩
      · rintro ⟨_, hw, rfl, ht⟩
        exact ⟨hw,ht⟩
    generalize eigenvalue B (a j).1 = w
    generalize h : ‖corner (b (a j).2)‖ = t
    have ht : 0 ≤ t := h ▸ norm_nonneg _
    by_cases hw : w ≤ q^2
    · rw [and_iff_right hw, ← energy_iff hR (sqrt_nonneg _) ht,
        sq_sqrt (sub_nonneg.mpr hw)]
      constructor <;> intro h' <;> linarith
    · exact iff_of_false (by nlinarith [sq_nonneg (π*t/R)]) (fun h' => hw h'.1)
  rw [count_reindex (box_ne hne r hR) e _ _ he, Finset.card_biUnion hd, Nat.cast_sum]
  simp [T, modes, S]

theorem riesz_sum (hn : 1 ≤ n) (hr : 1 ≤ r) (ho : IsOpen B) (hb : IsBounded B)
    (hne : B.Nonempty) (q : ℝ) :
    HeatDomain.rieszMean ((r:ℝ)/2) B (q^2) =
      ∑ i ∈ (finite_spectrum hn ho hb hne (q^2)).toFinset, (√(q^2 - eigenvalue B i))^r := by
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
  rw [HeatDomain.rieszMean, ite_eq_right hne.ne_empty,
    tsum_eq_sum (s := (finite_spectrum hn ho hb hne (q^2)).toFinset)]
  · refine Finset.sum_congr rfl fun i hi => ?_
    have hle : eigenvalue B i ≤ q^2 := (Set.Finite.mem_toFinset _).mp hi
    rw [max_eq_left (sub_nonneg.mpr hle), Real.rpow_div_two_eq_sqrt _ (sub_nonneg.mpr hle),
        Real.rpow_natCast]
  · intro i hi
    have hgt : q^2 < eigenvalue B i := lt_of_not_ge fun h => hi ((Set.Finite.mem_toFinset _).mpr h)
    rw [max_eq_right (sub_nonpos.mpr hgt.le), Real.zero_rpow (by positivity)]

theorem product_limit
    (hn : 1 ≤ n) (hr : 1 ≤ r) (ho : IsOpen B) (hb : IsBounded B)
    (hne : B.Nonempty) (q : ℝ) :
    Tendsto (fun R : ℝ => N (productBox B r R) (q^2) / R^r) atTop
      (𝓝 (L r * HeatDomain.rieszMean ((r:ℝ)/2) B (q^2))) := by
  rw [riesz_sum hn hr ho hb hne, Finset.mul_sum]
  refine (tendsto_finsetSum _ (fun i _ =>
    modes_limit hr (sqrt_nonneg (q^2 - eigenvalue B i)))).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
  rw [box_sum hn hr ho hb hne q hR, Finset.sum_div]

theorem product_le
    (hn : 1 ≤ n) (hr : 1 ≤ r) (ho : IsOpen B) (hb : IsBounded B)
    (hne : B.Nonempty) (q : ℝ) (hR : 0 < R) :
    N (productBox B r R) (q^2) / R^r ≤ L r * HeatDomain.rieszMean ((r:ℝ)/2) B (q^2) := by
  rw [box_sum hn hr ho hb hne q hR, Finset.sum_div, riesz_sum hn hr ho hb hne, Finset.mul_sum]
  exact Finset.sum_le_sum fun _ _ => scaled_modes_le hr hR (sqrt_nonneg _)

end Packing.ProductLimit
