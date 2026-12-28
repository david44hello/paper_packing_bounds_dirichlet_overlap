-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Repeated Fourier trials for the cube estimate in section 3.
module
public import Packing.Core
public import Packing.Stability.Trials
public import Packing.Stability.Lattice
public import Packing.Stability.Gram

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ComplexConjugate InnerProductSpace
namespace Packing.RepeatedTrials
open Classical Stability
variable {d n k r : ℕ} {R b A δ M : ℝ}

open Stability.Fourier

def m (R b : ℝ) (p : Lattice d) := weight d b (deviation (wave R p))
def root (R b : ℝ) (p : Lattice d) := Real.sqrt (m R b p)
def floorMass (b : ℝ) := b / (2 * logFactor b)

theorem floor_pos (hb : b ∈ Ioo (0 : ℝ) (1/8)) : 0 < floorMass b := by
  have h := zero_lt_one.trans_le (logFactor_ge (t := b) ⟨hb.1, by linarith [hb.2]⟩)
  exact div_pos hb.1 (by positivity)

theorem m_floor (hb : b ∈ Ioo (0 : ℝ) (1/8)) {p : Lattice d}
    (hp : b ≤ deviation (wave R p)) : floorMass b ≤ m R b p := by
  have hl := logFactor_ge (t := b) ⟨hb.1, by linarith [hb.2]⟩
  have hl' := zero_lt_one.trans_le hl
  generalize he : deviation (wave R p) = s at hp
  have hs := hb.1.trans_le hp
  unfold floorMass m weight
  rw [he]
  split
  · rw [div_le_iff₀ (by positivity)]
    nlinarith
  · split
    · rw [div_le_iff₀ (by positivity)]
      have h := Real.rpow_nonneg (div_nonneg hb.1.le hs.le) ((1:ℝ)/8)
      field_simp
      nlinarith [mul_nonneg (mul_nonneg hs.le h) hl'.le]
    · field_simp
      linarith

theorem root_pos (hb : b ∈ Ioo (0 : ℝ) (1/8)) {p : Lattice d}
    (hp : b ≤ deviation (wave R p)) : 0 < root R b p :=
  Real.sqrt_pos.mpr ((floor_pos hb).trans_le (m_floor hb hp))

theorem root_sq (hb : b ∈ Ioo (0 : ℝ) (1/8)) {p : Lattice d}
    (hp : b ≤ deviation (wave R p)) : root R b p ^ 2 = m R b p :=
  Real.sq_sqrt ((floor_pos hb).le.trans (m_floor hb hp))

def atIndex (I : Finset (Lattice d)) (i : Fin I.card) : Lattice d :=
  (I.equivFin.symm i).val

theorem atIndex_mem (I : Finset (Lattice d)) (i : Fin I.card) : atIndex I i ∈ I :=
  (I.equivFin.symm i).property

theorem atIndex_inj (I : Finset (Lattice d)) : Function.Injective (atIndex I) :=
  Subtype.val_injective.comp I.equivFin.symm.injective

theorem sum_index {E : Type} [AddCommMonoid E] (I : Finset (Lattice d)) (g : Lattice d → E) :
    ∑ i, g (atIndex I i) = ∑ p ∈ I, g p := by
  exact (Equiv.sum_comp I.equivFin.symm (fun i => g i.val)).trans (Finset.sum_attach I g)

def coords (I : Finset (Lattice d)) (R b : ℝ) : Modes d →ₗ[ℂ] Output I.card where
  toFun a := WithLp.toLp 2 (fun j => (root R b (atIndex I j) : ℂ) * a (atIndex I j))
  map_add' x y := by ext; simp [mul_add]
  map_smul' c x := by ext; simp; ring

variable {I : Finset (Lattice d)}

theorem sum_weight {a : Modes d} (ha : a.support ⊆ I) :
    (∑ p ∈ I, m R b p * ‖a p‖ ^ 2) = weightForm R b a := by
  symm
  exact Finset.sum_subset ha (fun p _ hp => by simp [Finsupp.notMem_support_iff.mp hp])

theorem coords_sq (hb : b ∈ Ioo (0 : ℝ) (1/8))
    (hi : ∀ p ∈ I, b ≤ deviation (wave R p)) (a : Modes d) :
    ‖coords I R b a‖ ^ 2 = ∑ p ∈ I, m R b p * ‖a p‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, ← sum_index]
  refine Finset.sum_congr rfl fun i _ => ?_
  change ‖(root R b (atIndex I i) : ℂ) * a (atIndex I i)‖ ^ 2 = _
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    root_sq hb (hi _ (atIndex_mem _ _))]

/-- Use the range of weighted restriction as the Hilbert space, so that no
choice of orthogonal basis for the unweighted polynomials is necessary. -/
theorem normalize (hb : b ∈ Ioo (0 : ℝ) (1/8)) {V : Submodule ℂ (Modes d)}
    (hv : Module.Finite ℂ V) (hr : ∀ a ∈ V, retained R b a) :
    ∃ T : Output (Module.finrank ℂ V) →ₗ[ℂ] Modes d,
      (∀ x, T x ∈ V) ∧ ∀ x, weightForm R b (T x) = ‖x‖ ^ 2 := by
  obtain ⟨I,hs,hi⟩ := select hv hr
  let L := (coords I R b).comp V.subtype
  have hinj : Function.Injective L := by
    intro a c h
    apply Subtype.ext
    ext p
    by_cases hp : p ∈ I
    · have he : atIndex I (I.equivFin ⟨p,hp⟩) = p := by simp [atIndex]
      have hh := congrArg (fun y : Output I.card => y (I.equivFin ⟨p,hp⟩)) h
      simp only [L, coords, LinearMap.comp_apply, Submodule.subtype_apply,
        LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp] at hh
      rw [he] at hh
      exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (root_pos hb (hi p hp)).ne') hh
    · have hz (u : V) : u.val p = 0 :=
        Finsupp.notMem_support_iff.mp (fun h => hp (hs _ u.property h))
      rw [hz,hz]
  let e := LinearEquiv.ofInjective L hinj
  suffices ∃ T : Output (Module.finrank ℂ (LinearMap.range L)) →ₗ[ℂ] Modes d,
      (∀ x, T x ∈ V) ∧ ∀ x, weightForm R b (T x) = ‖x‖ ^ 2 by
    rwa [LinearMap.finrank_range_of_inj hinj] at this
  let E := (stdOrthonormalBasis ℂ (LinearMap.range L)).repr.symm
  refine ⟨V.subtype.comp (e.symm.toLinearMap.comp E.toLinearEquiv.toLinearMap),
    fun x => (e.symm (E x)).property, fun x => ?_⟩
  let a := e.symm (E x)
  change weightForm R b a.val = _
  rw [← sum_weight (hs _ a.property), ← coords_sq hb hi]
  have he : coords I R b a.val = (E x).val :=
    congrArg Subtype.val (e.apply_symm_apply (E x))
  rw [he, Submodule.norm_coe, E.norm_map]

/-- Omit exactly the forbidden frequencies in the common finite window. -/
theorem shell_cut (hR : 1 ≤ R) (hu : R⁻¹ ≤ b) (hb : b ∈ Ioo (0 : ℝ) (1/8))
    (V : Submodule ℂ (Modes d)) (hv : Module.Finite ℂ V) :
    ∃ W : Submodule ℂ (Modes d), Module.Finite ℂ W ∧ W ≤ V ∧
      (∀ a ∈ W, retained R b a) ∧
      (Module.finrank ℂ V : ℝ) ≤ Module.finrank ℂ W + Radial.bandCost d * R^d * b := by
  obtain ⟨I,hs,_⟩ := select (R := R) (b := 0) hv (fun _ _ _ _ => abs_nonneg _)
  let J := I.filter (fun p => deviation (wave R p) < b)
  have hc := Radial.band_card hR J hu (by
    intro p hp
    have := (Finset.mem_filter.mp hp).2
    constructor <;> linarith [hb.1,hb.2])
  let L : V →ₗ[ℂ] (J → ℂ) := {
    toFun := fun a p => a.val p.val
    map_add' := by intros; ext; simp
    map_smul' := by intros; ext; simp }
  let W := (LinearMap.ker L).map V.subtype
  have hle : W ≤ V := by
    rintro _ ⟨a,_,rfl⟩
    exact a.property
  refine ⟨W, Submodule.finiteDimensional_of_le hle, hle, ?_, ?_⟩
  · rintro _ ⟨a,ha,rfl⟩ p hp
    by_contra! h
    have hj : p ∈ J := Finset.mem_filter.mpr ⟨hs _ a.property hp,h⟩
    exact Finsupp.mem_support_iff.mp hp
      (congrFun (LinearMap.mem_ker.mp ha) ⟨p,hj⟩)
  · have he : Module.finrank ℂ W = Module.finrank ℂ (LinearMap.ker L) :=
      (Submodule.equivSubtypeMap V (LinearMap.ker L)).finrank_eq.symm
    have hr' : Module.finrank ℂ (LinearMap.range L) ≤ J.card := by
      simpa using (Submodule.finrank_le (LinearMap.range L))
    have hdim := LinearMap.finrank_range_add_finrank_ker
      (K := ℂ) (V := ↥V) (V₂ := ↥J → ℂ) L
    rw [he, ← hdim, Nat.cast_add]
    linarith [(Nat.cast_le.mpr hr' : (Module.finrank ℂ (LinearMap.range L) : ℝ) ≤ J.card)]

end Packing.RepeatedTrials
