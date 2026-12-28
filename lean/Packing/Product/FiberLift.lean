-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Track both normalizations when extending a vertical vector field by zero.
module
public import Packing.Core
public import Packing.Product.Periodization
public import Packing.Product.Torsion

@[expose] public noncomputable section
open MeasureTheory Set
open scoped RealInnerProductSpace
namespace Packing.Product
variable {n r : ℕ}
local instance liftMeasure : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

def join (x : X n) (y : Fin r → ℝ) : X (n+r) := WithLp.toLp 2 (Fin.append x.ofLp y)

theorem join_preserving (n r : ℕ) :
    MeasurePreserving (fun p : X n × (Fin r → ℝ) => join p.1 p.2) volume volume := by
  have h1 := (PiLp.volume_preserving_ofLp (Fin n)).prod
    (MeasurePreserving.id (volume : Measure (Fin r → ℝ)))
  have h2 := volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin n ⊕ Fin r => ℝ)
  have h3 := volume_preserving_arrowCongr' (finSumFinEquiv (m := n) (n := r))
    (MeasurableEquiv.refl ℝ) (MeasurePreserving.id _)
  have h := (PiLp.volume_preserving_toLp (Fin (n+r))).comp (h3.comp (h2.comp h1))
  convert h using 1
  ext p j
  refine Fin.addCases ?_ ?_ j
  · intro i
    simp [join, MeasurableEquiv.arrowCongr', Equiv.arrowCongr', Equiv.arrowCongr]
    rfl
  · intro i
    simp [join, MeasurableEquiv.arrowCongr', Equiv.arrowCongr', Equiv.arrowCongr]
    rfl

theorem join_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : X (n+r) → E} (hi : Integrable f) :
    Integrable (fun x : X n => ∫ y : Fin r → ℝ, f (join x y)) ∧
    (∫ x : X n, ∫ y : Fin r → ℝ, f (join x y)) = ∫ z, f z := by
  have h := (join_preserving n r).integrable_comp_of_integrable hi
  have hj : MeasurableEmbedding (fun p : X n × (Fin r → ℝ) => join p.1 p.2) := by
    have hl : Continuous (fun p : X n × (Fin r → ℝ) => join p.1 p.2) := by
      unfold join
      apply (PiLp.continuous_toLp _ _).comp
      apply continuous_pi
      intro j
      refine Fin.addCases ?_ ?_ j <;> intro i <;> simp <;> fun_prop
    have hlinj : Function.Injective (fun p : X n × (Fin r → ℝ) => join p.1 p.2) := by
      intro p q h
      ext j
      · simpa [join] using congrArg (fun z : X (n+r) => z (Fin.castAdd r j)) h
      · simpa [join] using congrArg (fun z : X (n+r) => z (Fin.natAdd n j)) h
    exact hl.measurable.measurableEmbedding hlinj
  exact ⟨h.integral_prod_left, (integral_prod _ h).symm.trans
    ((join_preserving n r).integral_comp hj f)⟩

namespace Drum
variable (P : Drum n r)

def extY (h : VField n r P.F) := P.F.indicator (h : X (n+r) → X r)
def density (h : VField n r P.F) (z : X (n+r)) := ‖P.extY h z‖ ^ 2

theorem density_eq (h : VField n r P.F) :
    P.density h = P.F.indicator (fun z => ‖h z‖ ^ 2) := by
  ext z
  by_cases hz : z ∈ P.F <;> simp [density,extY,hz]

theorem density_int (h : VField n r P.F) : Integrable (P.density h) := by
  rw [P.density_eq, integrable_indicator_iff P.hF.measurableSet]
  exact (Lp.memLp h).norm.integrable_sq

theorem density_norm (h : VField n r P.F) : (∫ z, P.density h z) = ‖h‖^2 := by
  rw [P.density_eq, integral_indicator P.hF.measurableSet,
    ← real_inner_self_eq_norm_sq, L2.inner_def]
  simp_rw [real_inner_self_eq_norm_sq]

def innerMass (h : VField n r P.F) (x : X n) :=
  ∫ y : Fin r → ℝ, P.density h (join x y)

/-- On the unit cell, take the original field at (x/k,Ry) and multiply
its amplitude by k to preserve the divergence under dilation. -/
def Represents (h : VField n r P.F) (g : Fibers n r) : Prop :=
  ∀ᵐ x ∂volume.restrict P.base, ∀ᵐ y ∂volume.restrict (cell (0 : Lattice r)), ∀ j : Fin r,
    g x j (fun i => y i) =
      ((P.k * P.extY h (join (P.k⁻¹ • x) (P.R • y)) j : ℝ) : ℂ)

theorem inner_scale (h : VField n r P.F) (x : X n) :
    (∫ y in cell (0 : Lattice r), P.density h (join x (P.R • y))) =
      (P.R ^ r)⁻¹ * P.innerMass h x := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := cell (0 : Lattice r)) (by
    intro y hy
    have hout : join x (P.R • y) ∉ P.F := by
      intro hin
      apply hy
      intro j
      have hj := (P.sub hin).2 j
      simp [join] at hj
      simp
      exact ⟨pos_of_mul_pos_right hj.1 P.hR.le,
        (lt_of_mul_lt_mul_left (by simpa using hj.2 : P.R * y j < P.R * 1) P.hR.le).le⟩
    simp [density, extY, hout])]
  simpa only [Module.finrank_pi, Fintype.card_fin, smul_eq_mul, innerMass] using
    Measure.integral_comp_smul_of_nonneg volume
      (fun y : Fin r → ℝ => P.density h (join x y)) P.R (hR := P.hR.le)

theorem fiber_scale {h : VField n r P.F} {g : Fibers n r} (hg : P.Represents h g) :
    squareMass g =ᵐ[volume.restrict P.base]
      fun x => P.k^2 * ((P.R^r)⁻¹ * P.innerMass h (P.k⁻¹ • x)) := by
  filter_upwards [hg] with x hx
  have hI (j : Fin r) : Integrable (fun y : Torus r => ‖g x j y‖^2) :=
    (Lp.memLp (g x j)).norm.integrable_sq
  unfold squareMass
  rw [← integral_finsetSum _ (fun j _ => hI j), UnitAddTorus.integral_preimage _
    (fun _ => 0), ← P.inner_scale, ← integral_const_mul]
  have he : {y : Fin r → ℝ | ∀ j, y j ∈ Ioc 0 (0 + 1)} = cell (0 : Lattice r) := by
    simp [cell]
  rw [he]
  apply integral_congr_ae
  filter_upwards [hx] with y hy
  simp only [hy, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, ← Finset.mul_sum,
    density, EuclideanSpace.norm_sq_eq]

theorem mass_scale {h : VField n r P.F} {g : Fibers n r} (hg : P.Represents h g) :
    IntegrableOn (squareMass g) P.base ∧ P.Q * (∫ x in P.base, squareMass g x) ≤
      P.k ^ (n+r) * (P.k^2 * ‖h‖^2) := by
  obtain ⟨hi, he⟩ := join_integral (P.density_int h)
  have hfull : Integrable (fun x => P.k^2 * ((P.R^r)⁻¹ * P.innerMass h (P.k⁻¹ • x))) :=
    ((hi.comp_smul (inv_ne_zero P.hk.ne')).const_mul _).const_mul _
  refine ⟨hfull.integrableOn.congr_fun_ae (P.fiber_scale hg).symm, ?_⟩
  rw [integral_congr_ae (P.fiber_scale hg)]
  have hnon : ∀ x : X n, 0 ≤ P.k^2 * ((P.R^r)⁻¹ * P.innerMass h (P.k⁻¹ • x)) := by
    intro x
    have hR := P.hR
    have hn : 0 ≤ P.innerMass h (P.k⁻¹ • x) := integral_nonneg fun _ => sq_nonneg _
    positivity
  refine (mul_le_mul_of_nonneg_left
    (setIntegral_le_integral hfull (ae_of_all _ hnon)) P.Qpos.le).trans_eq ?_
  change (∫ x, P.innerMass h x) = ∫ z, P.density h z at he
  rw [P.density_norm] at he
  rw [integral_const_mul, integral_const_mul,
    Measure.integral_comp_smul_of_nonneg volume (P.innerMass h) P.k⁻¹
      (hR := (inv_pos.mpr P.hk).le), finrank_euclideanSpace, Fintype.card_fin, inv_pow, inv_inv,
    smul_eq_mul, he, Q, mul_pow, pow_add]
  have hR := P.hR
  field_simp
end Drum
end Packing.Product
