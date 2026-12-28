-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Packing.Geometry.Block

@[expose] public noncomputable section
open MeasureTheory Bornology Filter Set Topology
open scoped Function
namespace Packing

namespace Geometry
namespace Block
variable {d : ℕ} {S : Set (X d)} {b : ℝ} {u : X d → ℝ}

def occupied (S : Set (X d)) (Q : Block d) := vol (Q.region ∩ S)

def cost (S : Set (X d)) (u : X d → ℝ) (Q : Block d) :=
  ∫ x in Q.region, density S u x

def price (d : ℕ) : ℝ := 2 * (1 + ((d:ℝ) + 1)*2^d)
def K (d : ℕ) : ℝ := 2 * (2:ℝ)^d
def budget (d : ℕ) := K d * price d

theorem price_pos (d : ℕ) : 0 < price d := by unfold price; positivity
theorem two_le_K (d : ℕ) : 2 ≤ K d := by
  unfold K
  linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := d)]

theorem sum_integral (Q : Block d) {f : X d → ℝ} (h : Integrable f) :
    (∑ j, ∫ x in (Q.child j).region, f x) = ∫ x in Q.region, f x := by
  rw [← integral_iUnion_fintype (fun i => (Q.child i).op.measurableSet)
    Q.child_disjoint (fun _ => h.integrableOn)]
  exact setIntegral_congr_set Q.child_ae

theorem sum_cost (Q : Block d) (ho : IsOpen S) (hb : IsBounded S)
    (hu : u ∈ HeatDomain.testFunctions S) :
    (∑ j, cost S u (Q.child j)) = cost S u Q :=
  Q.sum_integral (density_integrable ho hb hu)

theorem sum_occupied (Q : Block d) (ho : IsOpen S) (hb : IsBounded S) :
    (∑ j, occupied S (Q.child j)) = occupied S Q := by
  let f := S.indicator (fun _ => (1:ℝ))
  have hi : Integrable f := (integrable_indicator_iff ho.measurableSet).mpr
    (integrableOn_const hb.measure_lt_top.ne)
  have he (A : Block d) : (∫ x in A.region, f x) = occupied S A := by
    rw [show f = S.indicator (fun _ => (1:ℝ)) from rfl,
      setIntegral_indicator ho.measurableSet, setIntegral_const, smul_eq_mul,mul_one]
    rfl
  simpa only [he] using Q.sum_integral hi

theorem cost_nonneg (S : Set (X d)) (u : X d → ℝ) (Q : Block d) : 0 ≤ cost S u Q :=
  integral_nonneg (density_nonneg _ _)

theorem sparse (Q : Block d) (ho : IsOpen S) (hb : IsBounded S)
    (hu : u ∈ HeatDomain.testFunctions S) (hq : 1 ≤ Q.side)
    (h : occupied S Q ≤ vol Q.region / 2) :
    occupied S Q ≤ price d * Q.side * cost S u Q := by
  have hv : 0 < vol Q.region := Q.volume_eq.symm ▸ pow_pos Q.pos d
  refine (low_density Q.op Q.bd Q.convex hv
    (mul_nonneg (by positivity) Q.pos.le) Q.dist_le ho hb hu h).trans ?_
  apply mul_le_mul_of_nonneg_right _ (cost_nonneg _ _ _)
  unfold price
  linarith

structure Selected (S : Set (X d)) (b : ℝ) (Q : Block d)
    {ι : Type} [Fintype ι] (L : ι → Block d) : Prop where
  inside : ∀ i, (L i).region ⊆ Q.region
  pair : Pairwise (Disjoint on fun i => (L i).region)
  width : ∀ i, b ≤ (L i).side
  volume : (∑ i, vol (L i).region) ≤ K d * occupied S Q
  loss : ∀ u ∈ HeatDomain.testFunctions S,
    occupied S Q - (∑ i, occupied S (L i)) + b * (∑ i, (L i).side^(d-1)) ≤
      budget d * b * cost S u Q

def CanCover (S : Set (X d)) (b : ℝ) (Q : Block d) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (L : ι → Block d), Selected S b Q L

theorem discard (Q : Block d) (ho : IsOpen S) (hb : IsBounded S)
    (h1 : 1 ≤ b) (h2 : b ≤ Q.side) (h3 : Q.side < 2*b)
    (hl : occupied S Q ≤ vol Q.region / 2) : CanCover S b Q := by
  refine ⟨Empty,inferInstance,Empty.elim,⟨fun i => i.elim,fun i => i.elim,fun i => i.elim,?_,?_⟩⟩
  · simp only [Finset.univ_eq_empty,Finset.sum_empty]
    exact mul_nonneg (by linarith [two_le_K d]) ENNReal.toReal_nonneg
  intro u hu
  simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero, mul_zero,add_zero]
  have hK := two_le_K d
  refine (Q.sparse ho hb hu (h1.trans h2) hl).trans ?_
  apply mul_le_mul_of_nonneg_right _ (cost_nonneg _ _ _)
  unfold budget
  rw [mul_right_comm, mul_comm (K d * b)]
  exact mul_le_mul_of_nonneg_left
    (h3.le.trans (mul_le_mul_of_nonneg_right hK (by linarith))) (price_pos d).le

theorem keep (hd : 2 ≤ d) (Q : Block d) (ho : IsOpen S) (hb : IsBounded S)
    (h1 : 1 ≤ b) (h2 : b ≤ Q.side) (hl : occupied S Q ≤ vol Q.region / 2)
    (j : Bits d) (hj : vol (Q.child j).region / 2 < occupied S (Q.child j)) :
    CanCover S b Q := by
  have hchild : occupied S (Q.child j) ≤ occupied S Q :=
    measureReal_mono (inter_subset_inter (Q.child_sub j) Subset.rfl) (Q.bd.subset inter_subset_left).measure_lt_top.ne
  have hv : vol Q.region ≤ K d * occupied S Q := by
    rw [Q.volume_eq]
    rw [volume_eq,show (Q.child j).side = Q.side/2 from rfl, div_pow] at hj
    have hh := (div_lt_iff₀ (by norm_num : (0:ℝ) < 2)).mp (hj.trans_le hchild)
    have h := (div_lt_iff₀ (by positivity : (0:ℝ) < 2^d)).mp hh
    unfold K
    linarith
  refine ⟨Unit,inferInstance,fun _ => Q,⟨fun _ => Subset.rfl,?_,fun _ => h2,by simpa using hv,?_⟩⟩
  · intro i k h
    exact (h (Subsingleton.elim i k)).elim
  intro u hu
  simp only [Fintype.sum_unique, sub_self,zero_add]
  have hs := Q.sparse ho hb hu (h1.trans h2) hl
  have hK : 0 ≤ K d := by linarith [two_le_K d]
  have hh := hv.trans (mul_le_mul_of_nonneg_left hs hK)
  rw [Q.volume_eq,show Q.side^d = Q.side * Q.side^(d-1) by
    rw [← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ d)]] at hh
  have hbound : Q.side^(d-1) ≤ budget d * cost S u Q := by
    apply le_of_mul_le_mul_left _ Q.pos
    unfold budget
    linarith only [hh]
  exact (mul_le_mul_of_nonneg_left hbound (by linarith : 0 ≤ b)).trans_eq (by ring)

end Block
end Geometry
end Packing
