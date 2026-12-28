-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Construct the fiber representation and the base products of an arbitrary vertical field.
module
public import Packing.Core
public import Packing.Product.Columns

@[expose] public noncomputable section
open MeasureTheory Set Filter
namespace Packing.Product
local instance loMeasure : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance loProb : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
variable {n r : ℕ} {P : Drum n r} {C : ℝ}

def unitCoord (θ : Torus r) : Fin r → ℝ :=
  (UnitAddTorus.measurableEquivPiIoc (fun _ => 0) θ).val

theorem cell_preserving (r : ℕ) :
    MeasurePreserving (@unitCoord r) volume (volume.restrict (cell 0)) := by
  have h := UnitAddTorus.measurePreserving_equivPiIoc (fun _ : Fin r => 0)
  have h' : MeasurableSet {y : Fin r → ℝ | ∀ j, y j ∈ Ioc 0 (0 + 1)} :=
    MeasurableSet.univ_pi' (fun _ => measurableSet_Ioc)
  have h'' := MeasurePreserving.mk measurable_subtypeVal (map_comap_subtypeVal h' volume)
  simpa [cell,Function.comp_def] using! h''.comp h

theorem to_cell (r : ℕ) : MeasurePreserving (fun y : Fin r → ℝ => (fun i => y i : Torus r))
    (volume.restrict (cell 0)) volume := by
  let q := fun y : Fin r → ℝ => (fun i => y i : Torus r)
  have hq : Measurable q :=
    Measurable.of_eval (fun i => AddCircle.measurable_mk'.comp (measurable_pi_apply i))
  refine ⟨hq, ?_⟩
  rw [← (cell_preserving r).map_eq, Measure.map_map hq (cell_preserving r).measurable]
  change Measure.map (q ∘ unitCoord) volume = volume
  rw [show q ∘ unitCoord = id from
    (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin r => 0)).symm_comp_self, Measure.map_id]

namespace Drum
variable (P : Drum n r) (h : VField n r P.F)

def coord (j : Fin r) (x : X n) (y : Fin r → ℝ) : ℂ :=
  ((P.k * P.extY h (P.pull x y) j : ℝ) : ℂ)

theorem coord_meas (j : Fin r) : Measurable (Function.uncurry (P.coord h j)) := by
  have h1 : Measurable (Function.uncurry P.pull) :=
    (join_preserving n r).measurable.comp
      ((measurable_const_smul P.k⁻¹).comp measurable_fst |>.prodMk
        ((measurable_const_smul P.R).comp measurable_snd))
  have h2 : Measurable (P.extY h) := (Lp.stronglyMeasurable h).measurable.indicator
    P.hF.measurableSet
  have h3 := (PiLp.volume_preserving_ofLp (Fin r)).measurable.comp (h2.comp h1)
  exact Complex.measurable_ofReal.comp (measurable_const.mul ((measurable_pi_apply j).comp h3))

theorem coord_mem (j : Fin r) : ∀ᵐ x ∂volume.restrict P.base,
    MemLp (P.coord h j x) 2 (volume.restrict (cell (0 : Lattice r))) := by
  have hi := (join_preserving n r).integrable_comp_of_integrable (P.density_int h)
  have hae := (Measure.quasiMeasurePreserving_smul (volume : Measure (X n))
    (inv_ne_zero P.hk.ne')).ae hi.prod_right_ae
  filter_upwards [ae_restrict_of_ae hae] with x hx
  have hmeas : Measurable (P.coord h j x) :=
    (P.coord_meas h j).comp (measurable_const.prodMk measurable_id)
  apply (memLp_two_iff_integrable_sq_norm hmeas.aestronglyMeasurable).mpr
  have hx' : Integrable (fun y : Fin r → ℝ => P.density h (P.pull x y)) :=
    hx.comp_smul P.hR.ne'
  refine (hx'.restrict.const_mul (P.k ^ 2)).mono'
    ((hmeas.norm.pow_const 2).aestronglyMeasurable) ?_
  filter_upwards with y
  simp only [coord, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, mul_pow,density,EuclideanSpace.norm_sq_eq]
  rw [abs_of_nonneg (by positivity)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  exact Finset.single_le_sum (f := fun i => (P.extY h (P.pull x y) i)^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ j)

theorem fibers_exist : ∃ g, P.Represents h g := by
  classical
  let v (x : X n) (j : Fin r) : Torus r → ℂ := P.coord h j x ∘ unitCoord
  let g : Fibers n r := fun x j =>
    if hv : MemLp (v x j) 2 volume then hv.toLp _ else 0
  refine ⟨g, ?_⟩
  filter_upwards [ae_all_iff.mpr (P.coord_mem h)] with x hx
  apply ae_all_iff.mpr
  intro j
  have hv : MemLp (v x j) 2 volume := (hx j).comp_measurePreserving (cell_preserving _)
  filter_upwards [(to_cell r).quasiMeasurePreserving.ae (hv.coeFn_toLp),
    ae_restrict_mem (cell_meas (0 : Lattice r))] with y hy hy'
  have he : unitCoord (fun i => y i : Torus r) = y := by
    have hh : ∀ j, y j ∈ Ioc 0 (0+1) := by simpa [cell] using hy'
    exact congrArg Subtype.val
      ((UnitAddTorus.measurableEquivPiIoc (fun _ : Fin r => 0)).apply_symm_apply ⟨y,hh⟩)
  change g x j _ = P.coord h j x y
  simp only [g, dite_eq_left hv]
  exact hy.trans (congrArg (P.coord h j x) he)
end Drum

namespace Drum
variable {h : VField n r P.F} {g : Fibers n r}

theorem coeff_meas (hg : P.Represents h g) (l : Lattice r) (j : Fin r) :
    AEStronglyMeasurable (fun x => UnitAddTorus.mFourierCoeff (g x j) l)
      (volume.restrict P.base) := by
  let f := fun x y => UnitAddTorus.mFourier (-l) (fun i => y i) * P.coord h j x y
  have hm : Measurable (Function.uncurry f) :=
    ((UnitAddTorus.mFourier (-l)).continuous.measurable.comp
      ((to_cell r).measurable.comp measurable_snd)).mul (P.coord_meas h j)
  have hs : StronglyMeasurable (fun x => ∫ y in cell (0 : Lattice r), f x y) :=
    hm.stronglyMeasurable.integral_prod_right
  refine hs.aestronglyMeasurable.congr ?_
  filter_upwards [hg] with x hx
  rw [UnitAddTorus.mFourierCoeff_eq_integral _ _ (fun _ => 0)]
  have he : {y : Fin r → ℝ | ∀ i, y i ∈ Ioc 0 (0+1)} = cell (0 : Lattice r) := by simp [cell]
  rw [he]
  apply integral_congr_ae
  filter_upwards [hx] with y hy
  exact congrArg (fun z : ℂ => UnitAddTorus.mFourier (-l) (fun i => y i) * z) (hy j).symm

theorem coeff_integrable (hg : P.Represents h g) (l : Lattice r) :
    MemLp (fcoeff P g l) 2 (volume.restrict P.base) := by
  have hm : AEStronglyMeasurable (fcoeff P g l) (volume.restrict P.base) := by
    exact (Finset.aestronglyMeasurable_fun_sum _ (fun j _ =>
      (coeff_meas hg l j).const_mul ((P.freq l j : ℝ) : ℂ))).const_mul Complex.I
  apply (memLp_two_iff_integrable_sq_norm hm).mpr
  refine ((P.mass_scale hg).1.integrable.const_mul (‖P.freq l‖^2)).mono'
    (hm.norm.pow 2) ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (sq_nonneg _), mul_comm]
  rcases (norm_nonneg (P.freq l)).eq_or_lt with hz|hz
  · simp [fcoeff_zero _ _ _ hz.symm, ← hz]
  exact (div_le_iff₀ (by positivity : 0 < ‖P.freq l‖ ^ 2)).mp
    (by simpa only [Finset.sum_singleton] using fiber_parseval P g x {l})
end Drum




/-- Spectral data independent of the choice of a vertical field. -/
structure BaseSystem (P : Drum n r) (C : ℝ) where
  phi : ℕ → BaseL2 P
  orth : Orthonormal ℂ phi
  bounded : ∀ i, ∃ K : ℝ, ∀ᵐ x ∂volume.restrict P.base, ‖phi i x‖ ≤ K
  diag : ∀ I : Finset ℕ, (∀ i ∈ I, P.eig i ≤ 2) →
    ∀ᵐ x ∂volume.restrict P.base, ∑ i ∈ I, ‖phi i x‖^2 ≤ C

namespace BaseSystem
variable (D : BaseSystem P C) {h : VField n r P.F} {g : Fibers n r}

theorem mul_mem (hg : P.Represents h g) (l : Lattice r) (i : ℕ) :
    MemLp (fun x => fcoeff P g l x * D.phi i x) 2 (volume.restrict P.base) := by
  obtain ⟨K,hK⟩ := D.bounded i
  have hm := Drum.coeff_integrable hg l
  refine hm.of_le_mul (c := K)
    (hm.aestronglyMeasurable.mul (Lp.aestronglyMeasurable _)) ?_
  filter_upwards [hK] with x hx
  rw [norm_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)

def attach (hg : P.Represents h g) : Field P C where
  h := g
  phi := D.phi
  orth := D.orth
  g l i := (D.mul_mem hg l i).toLp _
  mul l i := (D.mul_mem hg l i).coeFn_toLp
  fint l := (Drum.coeff_integrable hg l).norm.integrable_sq
  diag := D.diag

def lift (h : VField n r P.F) : Field P C := D.attach (P.fibers_exist h).choose_spec

theorem represents (h : VField n r P.F) : P.Represents h (D.lift h).h :=
  (P.fibers_exist h).choose_spec

end BaseSystem

end Packing.Product
