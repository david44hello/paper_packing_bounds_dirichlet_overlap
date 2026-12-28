-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Packing.Core
public import Packing.PhaseCosts.Energy
public import Packing.PhaseCosts.Approx

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
namespace Packing.PhaseCosts
open Classical Stability GramFactor Stability.Fourier Stability.Diagonal
variable {d : ℕ} {R τ M l : ℝ} {κ : Cutoffs} {f U : X d → ℝ}

variable {S : Finset (Stability.Lattice d)} {T : Modeset d}

variable {F G : X (d+1) → ℝ} {n : ℕ} {h δ : ℝ} {D : Disk d R τ}

def intensity (R : ℝ) (T : Modeset d) (q : S → ℝ) (x : Coeff d)
    (t : ℝ) (y : X d) := ‖synth R q (lineMap S T (pulse R) x t) y‖^2

theorem intensity_cont (R : ℝ) (T : Modeset d) (q : S → ℝ) (x : Coeff d) :
    Continuous (Function.uncurry (intensity R T q x)) := by
  unfold Function.uncurry intensity synth
  simp_rw [lineMap_apply]
  unfold pulse
  fun_prop

theorem actual_field (hr : 0 < R) (hf : Potential (cube (d+1) R) F M)
    (hT : ∀ p ∈ T, tailMode p ∈ S) (x : Coeff d) (p : X (d+1) → ℝ) (q : S → ℝ)
    (hp : ∀ j ∈ T, ∀ i : S, tailMode j = i.val → p (wave R j) = q i) :
    (∫ t, timed R F (intensity R T q x) t ∂line R) =
    R * Stability.average R (fun y => F y * ‖poly R p (embed T x) y‖^2) := by
  have hc : Continuous (fun y => ‖poly R p (embed T x) y‖^2) := by
    simp_rw [GramFactor.poly_embed]
    fun_prop
  have hi : Integrable (fun y => F y * ‖poly R p (embed T x) y‖^2) (cell (d+1) R) := by
    refine ((integrable_cell hc).const_mul M).mono'
      (hf.1.mul hc.aestronglyMeasurable) ?_
    filter_upwards [hf.2] with y hy
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hy.1 (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_right hy.2 (sq_nonneg _)
  rw [← split_average hr hi]
  simp_rw [poly_synth R x hT p q hp]
  rfl

def tested (R h : ℝ) (n : ℕ) (F : X (d+1) → ℝ) (φ : ℝ → X d → ℝ) :=
  ∑ j ∈ Finset.range n, ∫ t, frozenAt R h F φ j t ∂part h j

theorem quad_step {ι : Type} [Fintype ι] [DecidableEq ι] (b : ι → ℝ)
    (l : ℝ) (W U : ℕ → Mat ι) (j : ℕ) (v : ι → ℂ) :
    quad (stepSquare b l W U j) v = quad (diagR b * diagR b) v -
      l * quad (W j) v + 4 * quad (U j) v := by
  simp only [quad,stepSquare,Matrix.add_mulVec,Matrix.sub_mulVec,Matrix.smul_mulVec,
    dotProduct_add,dotProduct_sub,dotProduct_smul,Complex.add_re,Complex.sub_re,
    Complex.real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

section
variable {E : Type} [AddCommGroup E] [Module ℂ E]
  {x : E →ₗ[ℂ] Coeff d} {hz : ∀ v, atZero D.S T (x v) = 0}

theorem step_identity (hr : 0 < R) (ht : 0 < τ)
    (hT : ∀ p ∈ T, tailMode p ∈ D.S)
    (hf : Potential (cube (d+1) R) F 1) (hu : Potential (cube (d+1) R) G M)
    (g : Grid D κ F G n h) (v : E) (l : ℝ) :
    stepForm (axialPath D T hr x hz) g.s.h g.s.n (stepSquare D.b l g.s.W g.s.U) v =
      R * form T (dispersion R) (x v) +
      l * tested R h n (smoothField κ R F) (intensity R T (D.p κ) (x v)) -
      4 * tested R h n G (intensity R T (S := D.S) (fun _ => 1) (x v)) := by
  have hh : 0 < h := g.size ▸ g.s.hh
  have hR : (n:ℝ)*h = R := by simpa only [g.count,g.size] using g.s.length
  have hk := t_int R (kinetic_cont D T (x v))
  rw [stepForm,g.count,g.size,← kinetic_energy D hr ht hT (x v),← sum_parts hh hR hk,
    tested,tested,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := Finset.mem_range.mp hj
  have hw := frozen_int hh hR hj' (smoothing κ hr hf).1
    (intensity_cont R T (D.p κ) (x v))
  have hU := frozen_int hh hR hj' hu
    (intensity_cont R T (S := D.S) (fun _ => 1) (x v))
  have ha := hk.mono_measure (part_inc hh hR hj')
  rw [← integral_const_mul,← integral_const_mul,← integral_add ha (hw.const_mul _)]
  refine Eq.trans ?_ (integral_sub (ha.add (hw.const_mul l)) (hU.const_mul 4))
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [axialPath,LinearMap.comp_apply,quad_step,g.weval j hj',g.ueval j hj',
    kinetic,frozenAt,intensity]
  ring

end

section
variable {E : Type} [AddCommGroup E] [Module ℂ E]
  {x : E →ₗ[ℂ] Coeff d} {hz : ∀ v, atZero D.S T (x v) = 0}

/-- Uniform strict-index approximation needs only oscillation of the trial
intensities. No convergence of U in sup norm is required. -/
theorem trial_bound (hr : 0 < R) (ht : 0 < τ) (hl : 0 < l)
    (hT : ∀ p ∈ T, tailMode p ∈ D.S)
    (hf : Potential (cube (d+1) R) F 1) (hu : Potential (cube (d+1) R) G M)
    (g : Grid D κ F G n h) (v : E)
    (hp : Oscillation R h δ (intensity R T (D.p κ) (x v)))
    (h1 : Oscillation R h δ (intensity R T (S := D.S) (fun _ => 1) (x v))) :
    stepForm (axialPath D T hr x hz) g.s.h g.s.n (stepSquare D.b l g.s.W g.s.U) v ≤
      R * inside κ R l F G T (x v) +
        δ * (2*l*(R * Stability.average R F) + 8*(R * Stability.average R G)) := by
  have hh : 0 < h := g.size ▸ g.s.hh
  have hR : (n:ℝ)*h = R := by simpa only [g.count,g.size] using g.s.length
  obtain ⟨hg,he⟩ := smoothing κ hr hf
  have hsoft := grid_error hr hh hR hg (intensity_cont ..) hp
  have hattr := grid_error hr hh hR hu (intensity_cont ..) h1
  have hsw := actual_field hr hg hT (x v) (fun w => κ.P (‖transverse w‖^2))
    (D.p κ) (fun j _ i hi => by rw [transverse_sq,hi]; rfl)
  have hau := actual_field hr hu hT (x v) (fun _ => 1) (fun _ => 1) (fun _ _ _ _ => rfl)
  rw [hsw,he,abs_le] at hsoft
  rw [hau,abs_le] at hattr
  rw [step_identity hr ht hT hf hu g v l]
  unfold tested inside perturbation potentialForm
  linarith only [mul_le_mul_of_nonneg_left hsoft.2 hl.le,hattr.1]

end

end Packing.PhaseCosts
