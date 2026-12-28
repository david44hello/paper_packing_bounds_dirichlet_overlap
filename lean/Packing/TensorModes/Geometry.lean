-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.20 - Transport base volume times torus probability to the physical box with the exact Jacobian.
module
public import Packing.Core
public import Packing.Product.BaseHeat
public import Packing.Products

@[expose] public noncomputable section
open MeasureTheory Set Filter
open scoped InnerProductSpace ComplexConjugate Topology ContDiff ENNReal
namespace Packing.TensorModes
open Packing.Product
variable {n r : ℕ}

local instance torVol : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance torProb : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable (P : Drum n r)

def hor : X (n+r) →L[ℝ] X n where
  toFun z := WithLp.toLp 2 (fun i => z (Fin.castAdd r i))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i =>
    (EuclideanSpace.proj (Fin.castAdd r i)).continuous)

def vert : X (n+r) →L[ℝ] X r where
  toFun z := WithLp.toLp 2 (fun i => z (Fin.natAdd n i))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i =>
    (EuclideanSpace.proj (Fin.natAdd n i)).continuous)

def headX (z : X (n+r)) : X n := P.k • hor z
def tailY (z : X (n+r)) : Fin r → ℝ := P.R⁻¹ • (vert z : X r).ofLp

def rect : Set (X (n+r)) :=
  {z | headX P z ∈ P.base ∧ tailY P z ∈ cell (0 : Lattice r)}

theorem sub_rect : P.F ⊆ rect P := by
  intro z hz
  obtain ⟨hx,hy⟩ := P.sub hz
  refine ⟨⟨hor z,hx,rfl⟩,fun i => ?_⟩
  change P.R⁻¹ * z (Fin.natAdd n i) ∈ Ioc _ _
  simp only [Pi.zero_apply,Int.cast_zero,zero_add,mem_Ioc]
  exact ⟨mul_pos (inv_pos.mpr P.hR) (hy i).1, (inv_mul_le_iff₀ P.hR).mpr
    (by rw [mul_one]; exact (hy i).2.le)⟩

theorem rect_meas : MeasurableSet (rect P) := by
  have hh : Continuous (headX P) := by unfold headX; fun_prop
  have ht : Continuous (tailY P) :=
    (continuous_const (y := P.R⁻¹)).smul ((PiLp.continuous_ofLp _ _).comp vert.continuous)
  exact (P.baseOpen.measurableSet.preimage hh.measurable).inter
    ((cell_meas (0 : Lattice r)).preimage ht.measurable)

theorem rect_bound : Bornology.IsBounded (rect P) := by
  apply (box_bounded r P.hb (P.R+1)).subset
  intro z hz
  obtain ⟨⟨x,hx,hz'⟩,hy⟩ := hz
  have he : x = hor z := smul_right_injective _ P.hk.ne' hz'
  refine ⟨(show hor z ∈ P.B by rwa [← he]), fun i => ?_⟩
  specialize hy i
  change P.R⁻¹ * z (Fin.natAdd n i) ∈ Ioc _ _ at hy
  simp only [Pi.zero_apply,Int.cast_zero,zero_add,mem_Ioc] at hy
  exact ⟨pos_of_mul_pos_right hy.1 (inv_pos.mpr P.hR).le,
    lt_of_le_of_lt ((inv_mul_le_iff₀ P.hR).mp hy.2) (by linarith)⟩

theorem head_pull (x : X n) (y : Fin r → ℝ) : headX P (P.pull x y) = x := by
  have h : hor (P.pull x y) = P.k⁻¹ • x := by
    ext i
    change P.pull x y (Fin.castAdd r i) = _
    simp [Drum.pull, Product.join]
  rw [headX,h,smul_inv_smul₀ P.hk.ne']

theorem tail_pull (x : X n) (y : Fin r → ℝ) : tailY P (P.pull x y) = y := by
  have h : (vert (P.pull x y) : X r).ofLp = P.R • y := by
    ext i
    change P.pull x y (Fin.natAdd n i) = _
    simp [Drum.pull, Product.join]
  rw [tailY,h,inv_smul_smul₀ P.hR.ne']

theorem jac_pos : 0 < P.jac := by
  exact mul_pos (pow_pos P.hk _) (inv_pos.mpr (pow_pos P.hR _))

theorem pull_meas : Measurable (Function.uncurry P.pull) :=
  (join_preserving n r).measurable.comp
    ((measurable_const_smul P.k⁻¹).comp measurable_fst |>.prodMk
      ((measurable_const_smul P.R).comp measurable_snd))

theorem map_pull :
    Measure.map (Function.uncurry P.pull)
      ((volume.restrict P.base).prod (volume.restrict (cell (0 : Lattice r)))) =
      ENNReal.ofReal P.jac • volume.restrict (rect P) := by
  let A := fun x : X n => P.k⁻¹ • x
  let B := fun y : Fin r → ℝ => P.R • y
  have ha : Measurable A := measurable_const_smul _
  have hb : Measurable B := measurable_const_smul _
  have hs : Function.uncurry P.pull ⁻¹' rect P = P.base ×ˢ cell (0 : Lattice r) := by
    ext z
    simp [rect,Function.uncurry,head_pull,tail_pull]
  rw [Measure.prod_restrict,← hs,← Measure.restrict_map (pull_meas P) (rect_meas P)]
  change (Measure.map ((fun p : X n × (Fin r → ℝ) => Product.join p.1 p.2) ∘ Prod.map A B)
    (volume.prod volume)).restrict _ = _
  have hAB : Measurable (Prod.map A B) :=
    (ha.comp measurable_fst).prodMk (hb.comp measurable_snd)
  rw [← Measure.map_map (join_preserving n r).measurable hAB,
    ← Measure.map_prod_map _ _ ha hb]
  unfold A B
  erw [Measure.map_addHaar_smul volume (inv_ne_zero P.hk.ne'),
    Measure.map_addHaar_smul volume P.hR.ne', Measure.prod_smul_left, Measure.prod_smul_right,
    Measure.map_smul _ (join_preserving n r).measurable.aemeasurable,
    Measure.map_smul _ (join_preserving n r).measurable.aemeasurable, (join_preserving n r).map_eq,
    smul_smul, Measure.restrict_smul, finrank_euclideanSpace, Module.finrank_pi,
    Fintype.card_fin, Fintype.card_fin, inv_pow, inv_inv,
    abs_of_pos (pow_pos P.hk _), abs_of_pos (inv_pos.mpr (pow_pos P.hR _)),
    ← ENNReal.ofReal_mul (pow_pos P.hk _).le]
  rfl

abbrev spaceMeasure := (volume.restrict P.base).prod (volume : Measure (Torus r))

def sample (z : X n × Torus r) := P.pull z.1 (unitCoord z.2)

theorem sample_preserves : MeasurePreserving (sample P) (spaceMeasure P)
    (ENNReal.ofReal P.jac • volume.restrict (rect P)) := by
  have mp : MeasurePreserving (Function.uncurry P.pull)
      ((volume.restrict P.base).prod (volume.restrict (cell (0 : Lattice r))))
      (ENNReal.ofReal P.jac • volume.restrict (rect P)) := ⟨pull_meas P, map_pull P⟩
  exact mp.comp ((MeasurePreserving.id _).prod (cell_preserving r))

theorem sample_ae {p : X (n+r) → Prop} (h : ∀ᵐ x ∂volume.restrict (rect P), p x) :
    ∀ᵐ z ∂spaceMeasure P, p (sample P z) :=
  (sample_preserves P).quasiMeasurePreserving.ae
    ((Measure.ae_ennreal_smul_measure_iff (ENNReal.ofReal_ne_zero_iff.mpr (jac_pos P))).mpr h)

theorem pull_ae {p : X (n+r) → Prop} (h : ∀ᵐ x ∂volume.restrict (rect P), p x) :
    ∀ᵐ x ∂volume.restrict P.base, ∀ᵐ y ∂volume.restrict (cell (0 : Lattice r)), p (P.pull x y) := by
  apply Measure.ae_ae_of_ae_prod (p := fun z => p (Function.uncurry P.pull z))
  apply ae_of_ae_map (pull_meas P).aemeasurable
  rw [map_pull,Measure.ae_ennreal_smul_measure_iff (ENNReal.ofReal_ne_zero_iff.mpr (jac_pos P))]
  exact h

theorem sample_mem {E : Type} [NormedAddCommGroup E] {f : X (n+r) → E}
    (h : MemLp f 2 (volume.restrict (rect P))) :
    MemLp (fun z => f (sample P z)) 2 (spaceMeasure P) :=
  (h.smul_measure ENNReal.ofReal_ne_top).comp_measurePreserving (sample_preserves P)

theorem sample_integrable {E : Type} [NormedAddCommGroup E] {f : X (n+r) → E}
    (h : IntegrableOn f (rect P)) :
    Integrable (fun z => f (sample P z)) (spaceMeasure P) :=
  (sample_preserves P).integrable_comp_of_integrable ((integrable_smul_measure
    (ENNReal.ofReal_ne_zero_iff.mpr (jac_pos P)) ENNReal.ofReal_ne_top).mpr h)

theorem sample_integral {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : X (n+r) → E}
    (h : IntegrableOn f (rect P)) :
    (∫ z, f (sample P z) ∂spaceMeasure P) = P.jac • ∫ z in rect P, f z := by
  have hm := (sample_preserves P).map_eq
  have hi : Integrable f (Measure.map (sample P) (spaceMeasure P)) := by
    rw [hm]
    exact (integrable_smul_measure
      (ENNReal.ofReal_ne_zero_iff.mpr (jac_pos P)) ENNReal.ofReal_ne_top).mpr h
  rw [← integral_map (sample_preserves P).measurable.aemeasurable hi.aestronglyMeasurable,
    hm,integral_smul_measure,ENNReal.toReal_ofReal (jac_pos P).le]

end Packing.TensorModes
