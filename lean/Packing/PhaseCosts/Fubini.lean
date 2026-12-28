-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Packing.Core
public import Packing.PhaseCosts.Axial
public import Packing.PhaseCosts.Kernel

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
namespace Packing.PhaseCosts
open Classical Stability GramFactor Stability.Fourier Stability.Diagonal
variable {d : ℕ} {R τ M l : ℝ} {κ : Cutoffs} {f U : X d → ℝ}

abbrev cell (d : ℕ) (R : ℝ) := (volume : Measure (X d)).restrict (cube d R)
abbrev line (R : ℝ) := (volume : Measure ℝ).restrict (Ioo 0 R)

def pack (t : ℝ) (y : X d) : X (d+1) := WithLp.toLp 2 (Fin.cons t (WithLp.ofLp y))

def unpack (x : X (d+1)) : ℝ × X d :=
  (x 0,WithLp.toLp 2 fun i => x i.succ)

@[simp] theorem pack_first (t : ℝ) (y : X d) : pack t y 0 = t := by simp [pack]
@[simp] theorem pack_rest (t : ℝ) (y : X d) (i : Fin d) :
    pack t y i.succ = y i := by simp [pack]

theorem pack_preserving (d : ℕ) (R : ℝ) :
    MeasurePreserving (Function.uncurry (pack (d := d))) ((line R).prod (cell d R))
      (cell (d+1) R) := by
  have h1 := (volume_preserving_piFinSuccAbove (fun _ : Fin (d+1) => ℝ) 0).symm
  have h2 := (MeasurePreserving.id (volume : Measure ℝ)).prod
    (PiLp.volume_preserving_ofLp (Fin d))
  have h3 := (PiLp.volume_preserving_toLp (Fin (d+1))).comp (h1.comp h2)
  have he : Function.uncurry (pack (d := d)) =
      WithLp.toLp 2 ∘ (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d+1) => ℝ) 0).symm ∘
      Prod.map id (WithLp.ofLp : X d → Fin d → ℝ) := by
    funext z
    ext i
    cases i using Fin.cases <;>
      simp [Function.uncurry,MeasurableEquiv.piFinSuccAbove]
  have h : MeasurePreserving (Function.uncurry (pack (d := d))) (volume.prod volume) volume :=
    he.symm ▸ h3
  have eq : Function.uncurry (pack (d := d)) ⁻¹' cube (d+1) R =
      Ioo 0 R ×ˢ cube d R := by
    ext z
    simp [cube,Function.uncurry,Fin.forall_fin_succ]
  rw [line,cell,Measure.prod_restrict,← eq]
  exact h.restrict_preimage (cube_open _ _).measurableSet

theorem integral_packed {a : X (d+1) → ℝ} (ha : Integrable a (cell (d+1) R)) :
    (∫ t, ∫ y, a (pack t y) ∂cell d R ∂line R) = ∫ x, a x ∂cell (d+1) R := by
  let _ := finite_cell d R
  have h := pack_preserving d R
  have hi := h.integrable_comp_of_integrable ha
  refine (integral_prod _ hi).symm.trans ?_
  exact (integral_map h.measurable.aemeasurable (h.map_eq.symm ▸ ha.aestronglyMeasurable)).symm.trans
    (congrArg (fun μ => ∫ x, a x ∂μ) h.map_eq)

theorem pot_int (hf : Potential (cube d R) f M) : Integrable f (cell d R) := by
  let _ := finite_cell d R
  exact (integrable_const M).mono' hf.1 (hf.2.mono fun x h =>
    by simpa [Real.norm_eq_abs,abs_of_nonneg h.1] using h.2)

theorem split_average {a : X (d+1) → ℝ} (hr : 0 < R) (ha : Integrable a (cell (d+1) R)) :
    (∫ t, Stability.average R (fun y : X d => a (pack t y)) ∂line R) =
      R * Stability.average R a := by
  unfold Stability.average
  rw [integral_div,integral_packed ha,pow_succ]
  field_simp

theorem slide_pack {h : ℝ} (hr : 0 < R) {t : ℝ} (ht : t+h ∈ Ioo 0 R)
    {y : X d} (hy : y ∈ cube d R) :
    slide R h (pack t y) = pack (t+h) y := by
  have hw (u) (hu : u ∈ Ioo 0 R) : R * Int.fract (u/R) = u := by
    rw [Int.fract_eq_self.mpr ⟨div_nonneg hu.1.le hr.le,(div_lt_one hr).mpr hu.2⟩]
    exact mul_div_cancel₀ _ hr.ne'
  ext i
  cases i using Fin.cases with
  | zero => simpa [slide,wrap,axial] using hw _ ht
  | succ i => simpa [slide,wrap,axial] using hw _ (hy i)

end Packing.PhaseCosts
