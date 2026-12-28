-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Repeated Fourier trials for the cube estimate in section 3.
module
public import Packing.Core
public import Packing.RepeatedTrials.Potential

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ComplexConjugate InnerProductSpace
namespace Packing.RepeatedTrials
open Classical Stability
variable {d n k r : ℕ} {R b A δ M : ℝ}

open Stability.Fourier
variable {G : Set (X d)} {W : X d → ℝ} {η Z : ℝ}

theorem action_embed (I J : Finset (Lattice d)) (a : Lattice d → ℂ)
    (hJ : (embed I a).support ⊆ J) (C : Lattice d → Lattice d → ℂ) (p : Lattice d) :
    action J C (embed I a) p = ∑ q ∈ I, C p q * a q := by
  let h := fun q => C p q * embed I a q
  have hh (T : Finset (Lattice d)) (hT : (embed I a).support ⊆ T) :
      (∑ q ∈ T, h q) = ∑ q ∈ (embed I a).support, h q :=
    (Finset.sum_subset hT (fun q _ hq => by simp [h,Finsupp.notMem_support_iff.mp hq])).symm
  exact (hh J hJ).trans ((hh I (support_le a)).symm.trans
    (Finset.sum_congr rfl fun q hq => by simp only [h,embed_at a hq]))

theorem residual_action (κ : Cutoffs) (v : Field G R Z)
    (e : Fin n → HeatDomain.testFunctions G) (x : Block n)
    (I J : Finset (Lattice d)) (hJ : (embed I (coeffMap R e x)).support ⊆ J)
    (p : Lattice d) :
    action J (defect κ R v.f (PeriodicField.divCoeff R v.H))
      (embed I (coeffMap R e x)) p =
        diag κ R p * ∑ i, x i * residual R I v e p i := by
  rw [action_embed I J _ hJ]
  simp only [coeffMap,LinearMap.coe_mk,AddHom.coe_mk,residual,defect,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun q _ => ?_
  ring

theorem residual_action_sq (κ : Cutoffs) (v : Field G R Z)
    (e : Fin n → HeatDomain.testFunctions G) (x : Block n)
    (I J : Finset (Lattice d)) (hJ : (embed I (coeffMap R e x)).support ⊆ J)
    (p : Lattice d) :
    ‖action J (defect κ R v.f (PeriodicField.divCoeff R v.H))
      (embed I (coeffMap R e x)) p‖^2 ≤ sumSq x * ∑ i, ‖residual R I v e p i‖^2 := by
  rw [residual_action κ v e x I J hJ, norm_mul]
  refine le_trans ?_ (cs Finset.univ x (residual R I v e p))
  exact pow_le_pow_left₀ (by positivity)
    (mul_le_of_le_one_left (norm_nonneg _) (diag_le _ _ _)) 2

theorem mass_sum (I J : Finset (Lattice d)) (a : Lattice d → ℂ) :
    (∑ p ∈ J, ‖embed I a p‖^2) ≤ projMass I a := by
  have h : (∑ p ∈ J, ‖embed I a p‖^2) =
      ∑ p ∈ J ∩ I, ‖a p‖^2 := by
    symm
    refine (Finset.sum_congr rfl (g := fun p => ‖embed I a p‖^2)
      (fun p hp => by rw [embed_at _ (Finset.mem_inter.mp hp).2])).trans ?_
    refine Finset.sum_subset Finset.inter_subset_left (fun p hp hpi => ?_)
    have hz : p ∉ I := fun h => hpi (Finset.mem_inter.mpr ⟨hp,h⟩)
    rw [Finsupp.notMem_support_iff.mp (fun h => hz (support_le a h))]
    simp
  rw [h]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun _ _ _ => sq_nonneg _)

theorem small_defect (κ : Cutoffs) (hR : 0 < R) (hG : G ⊆ cube d R)
    (hb : b ∈ Ioo (0 : ℝ) (1/8)) (v : Field G R Z) (B : BasisTests G W η n)
    (I Q : Finset (Lattice d)) (hQ : ∀ p, ‖wave R p‖ ≤ 2 → p ∈ Q)
    (hres : (∑ p ∈ Q, ∑ i, ‖residual R I v B.e p i‖^2) ≤ (floorMass b)^2 / 16 * (R^d)⁻¹)
    (x : Block n) (hm : sumSq x / 2 ≤ projMass I (coeffMap R B.e x) * R^d)
    (hr : retained R b (embed I (coeffMap R B.e x))) :
    smallDefect κ R b v.f (PeriodicField.divCoeff R v.H) (embed I (coeffMap R B.e x)) := by
  intro J hJ _
  let a := coeffMap R B.e x
  let U := embed I a
  let D := defect κ R v.f (PeriodicField.divCoeff R v.H)
  let Y := action J D U
  let P := (R^d)⁻¹ * sumSq x
  have hP : 0 ≤ P := mul_nonneg (by positivity) (sumSq_nonneg x)
  have hfloor := floor_pos hb
  have h1 : (∑ p ∈ low R J, ‖conj (U p)‖^2) ≤ P := by
    simp only [RCLike.norm_conj]
    exact (mass_sum I (low R J) a).trans
      (sum_le_hasSum I (fun _ _ => sq_nonneg _) (coeff_mass hR hG B x))
  have h2 : (∑ p ∈ low R J, ‖Y p‖^2) ≤ (floorMass b)^2 / 16 * P := by
    have hsub : low R J ⊆ Q := fun p hp => hQ p (Finset.mem_filter.mp hp).2
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)).trans ?_
    refine (Finset.sum_le_sum (fun p _ =>
      residual_action_sq κ v B.e x I J hJ p)).trans ?_
    rw [← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left hres (sumSq_nonneg x)).trans_eq (by unfold P; ring)
  have h3 : 2 * ‖∑ p ∈ low R J, conj (U p) * Y p‖ ≤ floorMass b * (P/2) := by
    have hh := (cs (low R J) (fun p => conj (U p)) Y).trans
      (mul_le_mul h1 h2 (Finset.sum_nonneg fun _ _ => sq_nonneg _) hP)
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_left hh (sq_nonneg (2:ℝ))).trans_eq (by ring)
  have h4 : P/2 ≤ projMass I a := by
    unfold P
    rw [mul_div_assoc,inv_mul_eq_div,div_le_iff₀ (pow_pos hR d)]
    exact hm
  have h5 : floorMass b * projMass I a ≤ weightForm R b U := by
    apply le_of_mul_le_mul_right _ (pow_pos hR d)
    rw [mul_assoc]
    exact retained_mass hR hb I a hr
  exact (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (by norm_num : (0:ℝ) ≤ 2)).trans
    (h3.trans ((mul_le_mul_of_nonneg_left h4 hfloor.le).trans h5))

end Packing.RepeatedTrials
