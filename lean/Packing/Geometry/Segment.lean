-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Packing.Core

@[expose] public noncomputable section
open MeasureTheory Bornology Filter Set Topology
open scoped Function
namespace Packing

namespace Geometry
variable {d : ℕ} {A B Q : Set (X d)} {f : X d → ℝ} {t R : ℝ}

def seg (t : ℝ) (x y : X d) : X d := t • x + (1-t) • y

lemma seg_mem (hQ : Convex ℝ Q) (ht : t ∈ Icc (0:ℝ) 1) {x y : X d}
    (hx : x ∈ Q) (hy : y ∈ Q) : seg t x y ∈ Q :=
  hQ hx hy ht.1 (sub_nonneg.mpr ht.2) (by ring)

lemma seg_symm (t : ℝ) (x y : X d) : seg t x y = seg (1-t) y x := by
  simp only [seg,sub_sub_cancel,add_comm]

lemma seg_cont (t : ℝ) : Continuous (fun p : X d × X d => seg t p.1 p.2) := by
  unfold seg
  fun_prop

lemma seg_deriv (x y : X d) (t : ℝ) : HasDerivAt (fun s => seg s x y) (x-y) t := by
  have h := ((hasDerivAt_id' t).smul_const (x-y)).add_const y
  rw [one_smul] at h
  convert h using 1
  ext s : 1
  simp [seg,sub_smul,smul_sub]
  abel

lemma half_segment (ho : IsOpen Q) (hb : IsBounded Q) (hQ : Convex ℝ Q)
    (hA : A ⊆ Q) {y : X d} (hy : y ∈ Q) (hf : Continuous f) (hn : ∀ x, 0 ≤ f x)
    (ht : t ∈ Icc (1/2:ℝ) 1) :
    (∫ x in A, f (seg t x y)) ≤ 2^d * ∫ x in Q, f x := by
  have ht0 : 0 < t := by linarith [ht.1]
  let g := Q.indicator f
  have hi : Integrable g :=
    (integrable_indicator_iff ho.measurableSet).mpr
      ((hf.continuousOn.integrableOn_compact hb.isCompact_closure).mono_set subset_closure)
  have hg : ∀ x, 0 ≤ g x := fun _ => indicator_nonneg (fun x _ => hn x) _
  let z := (1-t) • y
  have hx : (∫ x, g (seg t x y)) = (t⁻¹)^d * ∫ x in Q, f x := by
    have h := Measure.integral_comp_inv_smul_of_nonneg
      (volume : Measure (X d)) (fun x => g (x+z)) (inv_pos.mpr ht0).le
    rw [integral_add_right_eq_self g z] at h
    simpa [X,HeatDomain.Space,seg,z,g,integral_indicator ho.measurableSet,smul_eq_mul] using h
  calc
    _ = ∫ x in A, g (seg t x y) := by
      apply integral_congr_ae
      have ham : ∀ᵐ x ∂volume.restrict A, x ∈ Q :=
        ae_mono (Measure.restrict_mono hA le_rfl) (ae_restrict_mem ho.measurableSet)
      filter_upwards [ham] with x hx
      exact (indicator_of_mem (seg_mem hQ ⟨ht0.le,ht.2⟩ hx hy) f).symm
    _ ≤ ∫ x, g (seg t x y) := by
      have hgi : Integrable (fun x => g (seg t x y)) := by
        exact (hi.comp_add_right z).comp_smul ht0.ne'
      exact setIntegral_le_integral hgi (Eventually.of_forall fun _ => hg _)
    _ ≤ _ := by
      rw [hx]
      apply mul_le_mul_of_nonneg_right _ (integral_nonneg hn)
      apply pow_le_pow_left₀ (inv_pos.mpr ht0).le
      rw [inv_le_iff_one_le_mul₀ ht0]
      linarith [ht.1]

lemma bounded_integrable {f : X d × X d → ℝ} (hA : IsBounded A) (hB : IsBounded B)
    (hf : Continuous f) : Integrable f ((volume.restrict A).prod (volume.restrict B)) := by
  rw [Measure.prod_restrict]
  exact (hf.continuousOn.integrableOn_compact
    (hA.isCompact_closure.prod hB.isCompact_closure)).mono_set
    (Set.prod_mono subset_closure subset_closure)

lemma segment_mean (ho : IsOpen Q) (hb : IsBounded Q) (hQ : Convex ℝ Q)
    (hA : A ⊆ Q) (hB : B ⊆ Q) (hf : Continuous f) (hn : ∀ x, 0 ≤ f x)
    (ht : t ∈ Icc (0:ℝ) 1) :
    (∫ p : X d × X d, f (seg t p.1 p.2) ∂(volume.restrict A).prod (volume.restrict B)) ≤
      volume.real Q * (2^d * ∫ x in Q, f x) := by
  have hi := bounded_integrable (hb.subset hA) (hb.subset hB) (hf.comp (seg_cont t))
  let M := (2:ℝ)^d * ∫ x in Q, f x
  have hM : 0 ≤ M := mul_nonneg (by positivity) (integral_nonneg hn)
  have ha : ∀ᵐ x ∂volume.restrict A, x ∈ Q :=
    ae_mono (Measure.restrict_mono hA le_rfl) (ae_restrict_mem ho.measurableSet)
  have hh : ∀ᵐ y ∂volume.restrict B, y ∈ Q :=
    ae_mono (Measure.restrict_mono hB le_rfl) (ae_restrict_mem ho.measurableSet)
  rcases le_total (1/2:ℝ) t with h|h
  · rw [integral_prod_symm _ (show Integrable
      (fun p : X d × X d => f (seg t p.1 p.2)) _ from hi)]
    refine (integral_mono_ae hi.integral_prod_right
      (integrableOn_const (C := M) (hb.subset hB).measure_lt_top.ne)
        (hh.mono fun y hy => half_segment ho hb hQ hA hy hf hn ⟨h,ht.2⟩)).trans ?_
    rw [setIntegral_const,smul_eq_mul]
    exact mul_le_mul_of_nonneg_right (measureReal_mono hB hb.measure_lt_top.ne) hM
  · rw [integral_prod _ (show Integrable
      (fun p : X d × X d => f (seg t p.1 p.2)) _ from hi)]
    refine (integral_mono_ae hi.integral_prod_left
      (integrableOn_const (C := M) (hb.subset hA).measure_lt_top.ne) ?_).trans ?_
    · filter_upwards [ha] with x hx
      have he := half_segment ho hb hQ hB hx hf hn
        (show 1-t ∈ Icc (1/2:ℝ) 1 from ⟨by linarith,by linarith [ht.1]⟩)
      change (∫ y in B, f (seg t x y)) ≤ _
      simp_rw [seg_symm t x]
      exact he
    · rw [setIntegral_const,smul_eq_mul]
      exact mul_le_mul_of_nonneg_right (measureReal_mono hA hb.measure_lt_top.ne) hM

end Geometry
end Packing
