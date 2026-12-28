-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.20 - Apply base Parseval to complex slices and integrate their projected masses.
module
public import Packing.Core
public import Packing.TensorModes.Geometry
public import Packing.Shell.Domain
import TauCeti.MeasureTheory.Function.Lp.Norm

@[expose] public noncomputable section
open MeasureTheory Set Filter
open scoped InnerProductSpace ComplexConjugate Topology ContDiff ENNReal
namespace Packing.TensorModes
open Packing.Product
variable {n r : ℕ}

attribute [local instance] torVol torProb

variable (P : Drum n r)

abbrev H := Shell.Hspace (rect P)
abbrev G := Shell.Fields (rect P)

theorem norm_l2 {α E : Type} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] (f : Lp E 2 μ) :
    (∫ x, ‖f x‖^2 ∂μ) = ‖f‖^2 := by
  rw [integral_norm_sq_eq_toReal_eLpNorm_sq (Lp.memLp _).aestronglyMeasurable,Lp.norm_def]

theorem base_real {f : X n → ℝ} (h : MemLp f 2 (volume.restrict P.base)) :
    HasSum (fun i => (∫ x in P.base, P.flow.basis i x * f x)^2)
      (∫ x in P.base, f x ^ 2) := by
  have he (i) : ⟪P.flow.basis i,h.toLp f⟫_ℝ = ∫ x in P.base, P.flow.basis i x * f x := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [h.coeFn_toLp] with x hx
    simp [hx,mul_comm]
  have hn : ‖h.toLp f‖^2 = ∫ x in P.base, f x ^ 2 := by
    rw [← norm_l2]
    apply integral_congr_ae
    filter_upwards [h.coeFn_toLp] with x hx
    simp [hx,Real.norm_eq_abs]
  simpa only [he,hn,Real.norm_eq_abs,sq_abs] using P.flow.basis.hasSum_norm_inner_sq (h.toLp f)

theorem base_complex {f : X n → ℂ} (h : MemLp f 2 (volume.restrict P.base)) :
    HasSum (fun i => ‖∫ x in P.base, conj (P.phi i x) * f x‖^2)
      (∫ x in P.base, ‖f x‖^2) := by
  have hr : MemLp (fun x => (f x).re) 2 (volume.restrict P.base) := h.re
  have hi : MemLp (fun x => (f x).im) 2 (volume.restrict P.base) := h.im
  have H := (base_real P hr).add (base_real P hi)
  rw [← integral_add hr.integrable_sq hi.integrable_sq] at H
  have norm (z : ℂ) : ‖z‖^2 = z.re^2+z.im^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply,sq,sq]
  simp_rw [norm]
  refine H.congr_fun fun i => ?_
  have hint : IntegrableOn (fun x => conj (P.phi i x) * f x) P.base := by
    have hh := L2.integrable_inner (𝕜 := ℂ) (P.phi i) (h.toLp _)
    apply hh.congr
    filter_upwards [h.coeFn_toLp] with x hx
    rw [hx,RCLike.inner_apply']
  have he1 : (∫ x in P.base, conj (P.phi i x) * f x).re =
      ∫ x in P.base, P.flow.basis i x * (f x).re := by
    refine (integral_re hint).symm.trans (integral_congr_ae ?_)
    filter_upwards [P.phi_ae i] with x hx
    simp [hx]
  have he2 : (∫ x in P.base, conj (P.phi i x) * f x).im =
      ∫ x in P.base, P.flow.basis i x * (f x).im := by
    refine (integral_im hint).symm.trans (integral_congr_ae ?_)
    filter_upwards [P.phi_ae i] with x hx
    simp [hx]
  simp only [he1,he2]

def projection (f : H P) (i : ℕ) (t : Torus r) :=
  ∫ x in P.base, conj (P.phi i x) * f (sample P (x,t))

def sliceMass (f : H P) (t : Torus r) :=
  ∫ x in P.base, ‖f (sample P (x,t))‖^2


theorem mass_integrable (f : H P) : Integrable (sliceMass P f) :=
  (sample_mem P (Lp.memLp f)).norm.integrable_sq.integral_prod_right

theorem mass_eq (f : H P) : (∫ t, sliceMass P f t) = P.jac * ‖f‖^2 := by
  have h := (Lp.memLp f).norm.integrable_sq
  have he := sample_integrable P h
  rw [← norm_l2 f, ← smul_eq_mul, ← sample_integral P h,integral_prod_symm _ he]
  rfl

theorem projection_int (f : H P) (i : ℕ) : Integrable (projection P f i) := by
  have hi : MemLp (fun x => conj (P.phi i x)) 2 (volume.restrict P.base) :=
    (Lp.memLp (P.phi i)).mono (Complex.continuous_conj.comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable (P.phi i))) (ae_of_all _ fun x => by simp)
  exact ((hi.comp_fst (volume : Measure (Torus r))).integrable_mul
    (sample_mem P (Lp.memLp f))).integral_prod_right

theorem proj_sum (f : H P) :
    ∀ᵐ t : Torus r, HasSum (fun i => ‖projection P f i t‖^2) (sliceMass P f t) := by
  filter_upwards [(sample_mem P (Lp.memLp f)).norm.integrable_sq.prod_left_ae] with t ht
  have hm : Measurable (fun x => f (sample P (x,t))) :=
    (Lp.stronglyMeasurable f).measurable.comp
      ((sample_preserves P).measurable.comp (measurable_id.prodMk measurable_const))
  exact base_complex P ((memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr ht)

theorem projection_l2 (f : H P) (i : ℕ) : MemLp (projection P f i) 2 volume := by
  have hm := (projection_int P f i).aestronglyMeasurable
  apply (memLp_two_iff_integrable_sq_norm hm).mpr
  apply (mass_integrable P f).mono' ((continuous_norm.pow 2).comp_aestronglyMeasurable hm)
  filter_upwards [proj_sum P f] with t ht
  change ‖‖projection P f i t‖^2‖ ≤ sliceMass P f t
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact (ht.summable.le_tsum i (fun _ _ => sq_nonneg _)).trans_eq ht.tsum_eq

theorem projection_mass (f : H P) :
    HasSum (fun i => ∫ t, ‖projection P f i t‖^2) (P.jac * ‖f‖^2) := by
  have hi (i) : Integrable (fun t => ‖projection P f i t‖^2) :=
    (projection_l2 P f i).norm.integrable_sq
  rw [← mass_eq]
  change Tendsto (fun s : Finset ℕ => ∑ i ∈ s, ∫ t, ‖projection P f i t‖^2) atTop _
  have he (s : Finset ℕ) : (∑ i ∈ s, ∫ t, ‖projection P f i t‖^2) =
      ∫ t, ∑ i ∈ s, ‖projection P f i t‖^2 :=
    (integral_finsetSum _ (fun i _ => hi i)).symm
  simp_rw [he]
  apply tendsto_integral_filter_of_dominated_convergence (sliceMass P f) _
    _ (mass_integrable P f)
  · exact (proj_sum P f).mono fun _ h => h
  · exact Eventually.of_forall fun s =>
      (integrable_finsetSum _ fun i _ => hi i).aestronglyMeasurable
  · refine Eventually.of_forall fun s => ?_
    filter_upwards [proj_sum P f] with t ht
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _)]
    exact sum_le_hasSum s (fun i _ => sq_nonneg _) ht

end Packing.TensorModes
