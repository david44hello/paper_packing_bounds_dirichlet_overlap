-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Packing.Geometry.Overlap
public import Packing.Stability.Counts

@[expose] public noncomputable section
open MeasureTheory Bornology Filter Set Topology
open scoped Function
namespace Packing

open Metric
namespace Geometry.Block
variable {d n : ℕ} {S : Set (X d)} {b : ℝ}

theorem selected_fin (hd : 2 ≤ d) (ho : IsOpen S) (hb : IsBounded S) (h1 : 1 ≤ b) :
    ∃ (n : ℕ) (L : Fin n → Block d),
      Pairwise (Disjoint on fun i => (L i).region) ∧ (∀ i, b ≤ (L i).side) ∧
      (∑ i, vol (L i).region) ≤ K d * vol S ∧
      vol S - (∑ i, occupied S (L i)) + b * (∑ i, (L i).side^(d-1)) ≤ budget d*b*loss S := by
  obtain ⟨ι,inst,L,hp,hw,hv,hl⟩ := selection hd ho hb h1
  let e := (Fintype.equivFin ι).symm
  refine ⟨Fintype.card ι, fun i => L (e i),fun i j hij => hp (e.injective.ne hij),
    fun i => hw (e i),?_,?_⟩
  · exact (e.sum_comp (fun j => vol (L j).region)).trans_le hv
  · rw [e.sum_comp (fun j => occupied S (L j)),e.sum_comp (fun j => (L j).side^(d-1))]
    exact hl

theorem missed (ho : IsOpen S) (hb : IsBounded S) {L : Fin n → Block d}
    (hp : Pairwise (Disjoint on fun i => (L i).region)) :
    vol (S \ ⋃ i, (L i).region) = vol S - ∑ i, occupied S (L i) := by
  let U := ⋃ i, (L i).region
  have hu : IsOpen U := isOpen_iUnion fun i => (L i).op
  have hvol : vol (S \ U) + vol (S ∩ U) = vol S :=
    measureReal_sdiff_add_inter hu.measurableSet hb.measure_lt_top.ne
  have he : vol (S ∩ U) = ∑ i, occupied S (L i) := by
    rw [inter_comm, show U = ⋃ i, (L i).region from rfl, iUnion_inter]
    exact measureReal_iUnion_fintype (μ := volume) (f := fun i => (L i).region ∩ S)
      (fun i j hij => (hp hij).mono inter_subset_left inter_subset_left)
      (fun i => ((L i).op.inter ho).measurableSet)
      (fun i => (hb.subset inter_subset_right).measure_lt_top.ne)
  exact eq_sub_iff_add_eq.mpr (he ▸ hvol)

theorem total_padded {L : Fin n → Block d} (h : 0 < b) (hw : ∀ i, b ≤ (L i).side)
    (hv : (∑ i, vol (L i).region) ≤ K d * vol S) :
    (∑ i, vol ((L i).pad h).region) ≤ 3^d*K d*vol S := by
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hv (by positivity : (0:ℝ) ≤ 3^d))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [volume_eq,volume_eq,← mul_pow]
  exact pow_le_pow_left₀ ((L i).pad h).pos.le
    (show (L i).side + 2*b ≤ 3*(L i).side by linarith [hw i]) _

theorem sum_thick {L : Fin n → Block d} (h : 0 < b) (hw : ∀ i, b ≤ (L i).side)
    (hs : b * (∑ i, (L i).side^(d-1)) ≤ budget d*b*loss S) :
    (∑ i, vol (thickening (b/4) (((L i).pad h).region \ (L i).region))) ≤
      collarConstant d * budget d * b * loss S := by
  refine (Finset.sum_le_sum fun i _ => (L i).thick_cost h (hw i)).trans ?_
  rw [← Finset.mul_sum, mul_assoc (collarConstant d) b]
  exact (mul_le_mul_of_nonneg_left hs (show 0 ≤ collarConstant d by
    unfold collarConstant; positivity)).trans_eq (by ring)

/-- Selection by dyadic subdivision. A cube of low density is retained as
soon as one child has density above one half. The local cost of each leaf
then bounds either its surface or the uncovered volume. -/
theorem covering (d : ℕ) (hd : 2 ≤ d) : Exterior.Covering d := by
  let A := max (max 1 ((8:ℝ)^d)) (max (3^d*K d) (max (budget d) (collarConstant d*budget d)))
  have ha : 1 ≤ A := le_trans (le_max_left _ _) (le_max_left _ _)
  have h8 : (8:ℝ)^d ≤ A := le_trans (le_max_right _ _) (le_max_left _ _)
  have htotal : 3^d*K d ≤ A := le_trans (le_max_left _ _) (le_max_right _ _)
  have hbudget : budget d ≤ A := le_trans (le_max_left _ _)
    (le_trans (le_max_right _ _) (le_max_right _ _))
  have hcollar : collarConstant d * budget d ≤ A := le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_max_right _ _))
  refine ⟨A,ha,?_⟩
  intro S ho hb hv b h1
  have h : 0 < b := by linarith
  have hL := Stability.loss_ge_zero S
  obtain ⟨n,L,hp,hw,hv',hs⟩ := selected_fin hd ho hb h1
  rw [← missed ho hb hp] at hs
  have ht : (∑ i, vol (thickening (b/4) (((L i).pad h).region \ (L i).region))) ≤
      A*b*loss S :=
    (sum_thick h hw ((le_add_of_nonneg_left ENNReal.toReal_nonneg).trans hs)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcollar h.le) hL)
  refine ⟨n,fun i => (L i).region, fun i => ((L i).pad h).region,
    ⟨fun i => (L i).op,hp,fun i => ⟨_,((L i).pad h).pos,_,((L i).pad h).image⟩,
     fun i => ((L i).pad h).op,fun i => ((L i).pad h).bd,?_,
     fun i => (L i).padded h,fun i => (L i).depth h,?_,?_,?_,?_,ht⟩⟩
  · intro i
    rw [volume_eq]
    exact pow_pos ((L i).pad h).pos _
  · exact fun x => (overlap h hp hw x).trans h8
  · exact (total_padded h hw hv').trans (mul_le_mul_of_nonneg_right htotal hv.le)
  · have hnn : 0 ≤ ∑ i, (L i).side^(d-1) := Finset.sum_nonneg fun i _ =>
      (pow_pos (L i).pos _).le
    exact ((le_add_of_nonneg_right (mul_nonneg h.le hnn)).trans hs).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hbudget h.le) hL)
  · refine le_trans ?_ ht
    apply Finset.sum_le_sum
    intro i _
    have hsub := (L i).thick_sdiff h (hw i)
    exact measureReal_mono (self_subset_thickening (by positivity : 0 < b/4) _)
      ((((L i).pad (by positivity : 0 < 2*b)).bd.subset
        (hsub.trans sdiff_subset)).measure_lt_top.ne)

end Geometry.Block
end Packing
