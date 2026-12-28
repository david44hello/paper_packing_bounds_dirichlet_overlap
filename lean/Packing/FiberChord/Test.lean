-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Test the weak cut equation with arbitrary base tests times vertical characters.
module
public import Packing.Core
public import Packing.FiberChord.Field

@[expose] public noncomputable section
open MeasureTheory Set
open scoped RealInnerProductSpace ContDiff
namespace Packing.FiberChord
open Packing.Product
variable {n r m : ℕ} {P : Drum n r} {C : ℝ}

local instance circleMeasure : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance circleProb : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

def phase (P : Drum n r) (l : Lattice r) : X (n+r) →L[ℝ] ℂ :=
  ∑ j : Fin r, (-Complex.I * (P.k : ℂ) * (P.freq l j : ℂ)) •
    (Complex.ofRealCLM.comp (PiLp.proj 2 (fun _ => ℝ) (Fin.natAdd n j)))

theorem phase_apply (P : Drum n r) (l : Lattice r) (z : X (n+r)) :
    phase P l z = ∑ j, -Complex.I * (P.k : ℂ) * (P.freq l j : ℂ) *
        (z (Fin.natAdd n j) : ℂ) := by
  simp [phase]

def character (P : Drum n r) (l : Lattice r) (z : X (n+r)) : ℂ :=
  Complex.exp (phase P l z)

theorem char_cont (P : Drum n r) (l : Lattice r) :
    ContDiff ℝ 1 (character P l) :=
  (phase P l).contDiff.cexp

theorem char_norm (P : Drum n r) (l : Lattice r) (z : X (n+r)) :
    ‖character P l z‖ = 1 := by
  simp [character, Complex.norm_exp, phase_apply, Complex.re_sum]

theorem char_pull (P : Drum n r) (l : Lattice r) (x : X n) (y : Fin r → ℝ) :
    character P l (P.pull x y) = UnitAddTorus.mFourier (-l) (fun i => y i) := by
  rw [character,phase_apply,Complex.exp_sum,UnitAddTorus.mFourier,ContinuousMap.coe_mk]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [AddCircle.fourier_coe_apply]
  congr 1
  simp [Drum.freq,Drum.pull,join]
  have hk : (P.k : ℂ) ≠ 0 := by exact_mod_cast P.hk.ne'
  have hR : (P.R : ℂ) ≠ 0 := by exact_mod_cast P.hR.ne'
  field_simp

/-- Multiplying by a horizontal test does not change the vertical derivative. -/
theorem test_deriv (P : Drum n r) (l : Lattice r) {u : X n → ℝ}
    (hu : ContDiff ℝ 1 u) (z w : X (n+r)) (hw : hor n r w = 0) :
    fderiv ℝ ((u ∘ hor n r) • character P l) z w =
      u (hor n r z) • (character P l z * phase P l w) := by
  have hd := ((hu.differentiable (by simp) _).hasFDerivAt.comp z
    (hor n r).hasFDerivAt).smul (phase P l).hasFDerivAt.cexp
  rw [show fderiv ℝ ((u ∘ hor n r) • character P l) z = _ from hd.fderiv]
  simp [hw,character]

theorem base_test {f : X (n+r) → ℂ} (hf : Integrable f)
    {u : X n → ℝ} (hu : Continuous u) (hs : HasCompactSupport u) :
    (∫ x : X n, u x • ∫ y : Fin r → ℝ, f (join x y)) =
      ∫ z, u (hor n r z) • f z := by
  obtain ⟨M,hM⟩ := hs.isCompact.exists_bound_of_continuousOn hu.continuousOn
  have hb (z : X (n+r)) : ‖(u ∘ hor n r) z‖ ≤ max M 0 := by
    by_cases h : hor n r z ∈ tsupport u
    · exact (hM _ h).trans (le_max_left _ _)
    · simpa only [Function.comp_apply, image_eq_zero_of_notMem_tsupport h, norm_zero]
        using le_max_right M (0 : ℝ)
  have hi := hf.bdd_smul _ (hu.comp (hor n r).continuous).aestronglyMeasurable (ae_of_all _ hb)
  refine Eq.trans ?_ (join_integral hi).2
  apply integral_congr_ae
  filter_upwards with x
  rw [← integral_smul]
  apply integral_congr_ae
  filter_upwards with y
  have hx : hor n r (join x y) = x := by ext j; simp [join]
  change u x • f (join x y) = u (hor n r (join x y)) • f (join x y)
  rw [hx]

namespace Cut
variable {H : X (n+r) → X (n+r)} {B t : ℝ} (D : Cut P H B t)

/-- The two sides of the distributional equation after testing in y. -/
def left (l : Lattice r) (z : X (n+r)) := character P l z * (-phase P l (D.G z))
def right (l : Lattice r) (z : X (n+r)) := character P l z * (D.g z : ℂ)

theorem weak_fiber (l : Lattice r) :
    ∀ᵐ x : X n, (∫ y : Fin r → ℝ, D.left l (join x y)) =
      ∫ y : Fin r → ℝ, D.right l (join x y) := by
  have hc := (char_cont P l).continuous.aestronglyMeasurable (μ := volume)
  have hb := ae_of_all (volume : Measure (X (n+r))) fun z => (char_norm P l z).le
  have hi : Integrable (D.left l) :=
    ((phase P l).integrable_comp D.intG).neg.bdd_mul hc hb
  have hj : Integrable (D.right l) := (D.intg.ofReal (𝕜 := ℂ)).bdd_mul hc hb
  apply ae_eq_of_integral_contDiff_smul_eq (join_integral hi).1.locallyIntegrable
    (join_integral hj).1.locallyIntegrable
  intro u hu hs
  rw [base_test hi hu.continuous hs, base_test hj hu.continuous hs]
  have hu' : ContDiff ℝ 1 u := hu.of_le (by simp)
  have h := D.weak ((u ∘ hor n r) • character P l)
    ((hu'.comp (hor n r).contDiff).smul (char_cont P l))
  simp_rw [fun z => test_deriv P l hu' z _ (D.vert z)] at h
  simp only [left, mul_neg, smul_neg, integral_neg, h, neg_neg]
  apply integral_congr_ae
  filter_upwards with z
  change D.g z • (u (hor n r z) • character P l z) = _
  simp only [right, Complex.real_smul]
  ring

/-- The full y-integral can be restricted to the fundamental cell. Both cut
fields vanish outside F, including at the top and bottom of the box. -/
theorem scale_cell {f : X (n+r) → ℂ} (hf : ∀ z ∉ P.F, f z = 0) (x : X n) :
    (∫ y in cell (0 : Lattice r), f (P.pull x y)) =
      ((P.R ^ r)⁻¹ : ℝ) • ∫ y : Fin r → ℝ, f (join (P.k⁻¹ • x) y) := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun y hy => hf _ (fun hin => hy (P.pull_inside hin).2))]
  simpa only [Module.finrank_pi, Fintype.card_fin, Drum.pull] using
    Measure.integral_comp_smul_of_nonneg volume
      (fun y : Fin r → ℝ => f (join (P.k⁻¹ • x) y)) P.R (hR := P.hR.le)

theorem weak_cell (l : Lattice r) :
    ∀ᵐ x ∂volume.restrict P.base,
      (∫ y in cell (0 : Lattice r), D.left l (P.pull x y)) =
      ∫ y in cell (0 : Lattice r), D.right l (P.pull x y) := by
  have he := (Measure.quasiMeasurePreserving_smul (volume : Measure (X n))
    (inv_ne_zero P.hk.ne')).ae (D.weak_fiber l)
  filter_upwards [ae_restrict_of_ae he] with x hx
  rw [scale_cell (P := P) (f := D.left l) (by
    intro z hz; simp [left,(D.off z hz).1]),
    scale_cell (P := P) (f := D.right l) (by
    intro z hz; simp [right,(D.off z hz).2])]
  exact congrArg (fun a : ℂ => ((P.R ^ r)⁻¹ : ℝ) • a) hx

end Cut
end Packing.FiberChord
