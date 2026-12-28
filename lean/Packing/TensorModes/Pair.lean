-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.20 - Restrict complex coordinate fields to F and continuously assemble their real and imaginary parts.
module
public import Packing.Core
public import Packing.TensorModes.Gradient

@[expose] public noncomputable section
open MeasureTheory Set Filter
open scoped InnerProductSpace ComplexConjugate Topology ContDiff ENNReal
namespace Packing.TensorModes
open Packing.Product
variable {n r : ℕ}

attribute [local instance] torVol torProb

variable (P : Drum n r)

abbrev Y := Fin r → H P
abbrev Raw := H P × Y P

def restrictF : H P →L[ℂ] Shell.Hspace P.F := by
  have hm := Measure.restrict_mono (μ := volume) (sub_rect P) le_rfl
  let h (f : H P) := (Lp.memLp f).mono_measure hm
  let L : H P →ₗ[ℂ] Shell.Hspace P.F := {
    toFun := fun f => (h f).toLp _
    map_add' := fun f g => by
      apply Lp.ext
      refine ((h (f+g)).coeFn_toLp.trans ?_).trans (Lp.coeFn_add _ _).symm
      filter_upwards [(h f).coeFn_toLp,(h g).coeFn_toLp,ae_mono hm (Lp.coeFn_add f g)]
        with x hx hy hz
      simp only [hz,Pi.add_apply,hx,hy]
    map_smul' := fun c f => by
      apply Lp.ext
      refine ((h (c • f)).coeFn_toLp.trans ?_).trans (Lp.coeFn_smul c _).symm
      filter_upwards [(h f).coeFn_toLp,ae_mono hm (Lp.coeFn_smul c f)] with x hx hy
      simp [hx,hy] }
  refine L.mkContinuous 1 ?_
  intro f
  change ‖(h f).toLp _‖ ≤ 1 * ‖f‖
  rw [Lp.norm_toLp,one_mul,Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.memLp f).eLpNorm_ne_top (eLpNorm_mono_measure _ hm)

theorem restrictF_ae (f : H P) :
    ∀ᵐ z ∂volume.restrict P.F, restrictF P f z = f z :=
  ((Lp.memLp f).mono_measure (Measure.restrict_mono (sub_rect P) le_rfl)).coeFn_toLp

def embedCoord (j : Fin r) (L : ℂ →L[ℝ] ℝ) : ℂ →L[ℝ] X r :=
  L.smulRight (EuclideanSpace.single j 1)

def assemble (L : ℂ →L[ℝ] ℝ) (g : Y P) : VField n r P.F :=
  ∑ j, (embedCoord j L).compLpL 2 (volume.restrict P.F) (restrictF P (g j))

theorem assemble_ae (L : ℂ →L[ℝ] ℝ) (g : Y P) :
    ∀ᵐ x ∂volume.restrict P.F, ∀ j, assemble P L g x j = L (g j x) := by
  let a (j : Fin r) := (embedCoord j L).compLpL 2 (volume.restrict P.F) (restrictF P (g j))
  have h (j) : ∀ᵐ x ∂volume.restrict P.F, a j x = embedCoord j L (g j x) := by
    filter_upwards [(embedCoord j L).coeFn_compLpL (restrictF P (g j)),restrictF_ae P (g j)]
      with x hx hy
    exact hx.trans (congrArg _ hy)
  filter_upwards [Lp.coeFn_finsetSum Finset.univ a,ae_all_iff.mpr h] with x hx hy
  intro j
  change (EuclideanSpace.proj j : X r →L[ℝ] ℝ) ((∑ i, a i : VField n r P.F) x) = _
  rw [hx,Finset.sum_apply,map_sum]
  simp [hy,embedCoord]

def pair : Y P →+ GradPair P where
  toFun g := (assemble P Complex.reCLM g,assemble P Complex.imCLM g)
  map_zero' := by simp [assemble]
  map_add' g h := by simp [assemble,Finset.sum_add_distrib]

theorem pair_cont : Continuous (pair P) := by
  have h (L : ℂ →L[ℝ] ℝ) : Continuous (assemble P L) := by
    unfold assemble
    fun_prop
  exact (h _).prodMk (h _)

theorem pair_ae (g : Y P) : ∀ᵐ x ∂volume.restrict P.F, ∀ j,
    ((pair P g).1 x j : ℂ) + Complex.I * ((pair P g).2 x j : ℂ) = g j x := by
  filter_upwards [assemble_ae P Complex.reCLM g, assemble_ae P Complex.imCLM g] with x hr hi
  intro j
  change (assemble P Complex.reCLM g x j : ℂ) +
    Complex.I * (assemble P Complex.imCLM g x j : ℂ) = _
  rw [hr,hi,mul_comm]
  exact Complex.re_add_im _

theorem pair_smul (c : ℂ) (g : Y P) :
    pair P (c • g) = pairScale c (pair P g) := by
  have hs (j) := ae_mono (Measure.restrict_mono (sub_rect P) le_rfl)
    (Lp.coeFn_smul c (g j))
  apply Prod.ext
  · apply Lp.ext
    filter_upwards [assemble_ae P Complex.reCLM (c • g),assemble_ae P Complex.reCLM g,
      assemble_ae P Complex.imCLM g, ae_all_iff.mpr hs,
      Lp.coeFn_sub (c.re • (pair P g).1) (c.im • (pair P g).2),
      Lp.coeFn_smul c.re (pair P g).1,Lp.coeFn_smul c.im (pair P g).2]
      with x hc hr hi hx h1 h2 h3
    ext j
    simp only [pairScale,h1,Pi.sub_apply,h2,h3,Pi.smul_apply,PiLp.sub_apply,PiLp.smul_apply,
      smul_eq_mul]
    change assemble P Complex.reCLM (c • g) x j = _
    rw [hc,Pi.smul_apply,hx,Pi.smul_apply,smul_eq_mul]
    have hr' : (pair P g).1 x j = (g j x).re := hr j
    have hi' : (pair P g).2 x j = (g j x).im := hi j
    rw [hr',hi']
    exact Complex.mul_re _ _
  · apply Lp.ext
    filter_upwards [assemble_ae P Complex.imCLM (c • g),assemble_ae P Complex.reCLM g,
      assemble_ae P Complex.imCLM g, ae_all_iff.mpr hs,
      Lp.coeFn_add (c.im • (pair P g).1) (c.re • (pair P g).2),
      Lp.coeFn_smul c.im (pair P g).1,Lp.coeFn_smul c.re (pair P g).2]
      with x hc hr hi hx h1 h2 h3
    ext j
    simp only [pairScale,h1,Pi.add_apply,h2,h3,Pi.smul_apply,PiLp.add_apply,PiLp.smul_apply,
      smul_eq_mul]
    change assemble P Complex.imCLM (c • g) x j = _
    rw [hc,Pi.smul_apply,hx,Pi.smul_apply,smul_eq_mul]
    have hr' : (pair P g).1 x j = (g j x).re := hr j
    have hi' : (pair P g).2 x j = (g j x).im := hi j
    rw [hr',hi']
    exact (Complex.mul_im _ _).trans (add_comm _ _)

end Packing.TensorModes
