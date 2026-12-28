-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Choose the free modes, low resolvent band and shell on a finite period.
module
public import Packing.Core
public import Packing.Filler.Torus

@[expose] public noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace Packing.LowerTrials
open Filler
variable {d n K J a : ℕ} {R t γ b A C : ℝ} {Z : Cell d}

/-- Bounded norm windows in the dual lattice are finite at every period. -/
theorem finite_window (hR : 0 < R) (r : ℝ) :
    {p : Lattice d | ‖frequency R p‖ ^ 2 ≤ r}.Finite := by
  let m : ℤ := ⌈Real.sqrt r * R / (2 * Real.pi)⌉
  refine (Set.Finite.pi' (fun _ : Fin d => Set.finite_Icc (-m) m)).subset ?_
  intro p hp i
  have hi := (PiLp.norm_apply_le (frequency R p) i).trans
    (Real.le_sqrt_of_sq_le (show ‖frequency R p‖ ^ 2 ≤ r from hp))
  change ‖2 * Real.pi * (p i : ℝ) / R‖ ≤ _ at hi
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hR, abs_mul,
    abs_of_pos (by positivity : 0 < 2 * Real.pi), div_le_iff₀ hR, mul_comm,
    ← le_div_iff₀ (by positivity : 0 < 2 * Real.pi)] at hi
  have h : |p i| ≤ m := by exact_mod_cast hi.trans (Int.le_ceil _)
  exact abs_le.mp h

def index (I : Finset (Lattice d)) (i : Fin I.card) := (I.equivFin.symm i).val

theorem index_inj (I : Finset (Lattice d)) : Function.Injective (index I) :=
  Subtype.val_injective.comp I.equivFin.symm.injective

theorem index_mem (I : Finset (Lattice d)) (i : Fin I.card) : index I i ∈ I :=
  (I.equivFin.symm i).property

theorem index_exists {I : Finset (Lattice d)} {p : Lattice d} (hp : p ∈ I) :
    ∃ i, index I i = p := ⟨I.equivFin ⟨p,hp⟩, by simp [index]⟩

theorem windows (d : ℕ) (hR : 0 < R) (hg : 0 < γ) (t C : ℝ) :
    ∃ F I E : Finset (Lattice d),
      (∀ p, p ∈ F ↔ ‖frequency R p‖ ^ 2 ≤ 1 - t) ∧
      (∀ p, p ∈ I ↔ -t < excess R p ∧ excess R p ≤ C) ∧ Wide R γ t E := by
  have hi : {p : Lattice d | -t < excess R p ∧ excess R p ≤ C}.Finite := by
    refine (finite_window hR (1 + C)).subset ?_
    intro p hp
    exact sub_le_iff_le_add'.mp hp.2
  have he : {p : Lattice d | γ ^ 2 * |excess R p| ≤ 64*t}.Finite := by
    refine (finite_window hR (1 + 64*t / γ^2)).subset ?_
    intro p hp
    apply sub_le_iff_le_add'.mp
    exact (le_abs_self (excess R p)).trans ((le_div_iff₀' (by positivity)).mpr hp)
  exact ⟨(finite_window hR (1 - t)).toFinset, hi.toFinset, he.toFinset,
    fun _ => Set.Finite.mem_toFinset _, fun _ => Set.Finite.mem_toFinset _,
    fun _ => Set.Finite.mem_toFinset _⟩

def mid (R t C : ℝ) (I : Finset (Lattice d)) : Prop :=
  ∀ p, p ∈ I ↔ -t < excess R p ∧ excess R p ≤ C

variable {I : Finset (Lattice d)}

theorem mid.pos (h : mid R t C I) (hg : 0 < γ) (ht : 0 < t) (i : Fin I.card) :
    0 < shiftM R γ t (index I i) := by
  have hi := ((h _).mp (index_mem I i)).1
  unfold shiftM
  nlinarith

def band (R γ t : ℝ) (I : Finset (Lattice d)) : Band :=
  ⟨I.card, fun i => ‖frequency R (index I i)‖,
    fun i => ((Real.sqrt (R^d) * Real.sqrt (shiftM R γ t (index I i)))⁻¹) ^ 2,
    fun _ => norm_nonneg _, fun _ => sq_nonneg _⟩

def sample (hR : 0 < R) (hg : 0 < γ) (ht : 0 < t) (hc : 1 ≤ C) (h : mid R t C I) :
    Sample (band R γ t I) d R γ t C where
  idx := index I
  inj := index_inj I
  radius _ := rfl
  weight i := by
    have hp := h.pos hg ht i
    change ((Real.sqrt (R^d) * Real.sqrt (shiftM R γ t (index I i)))⁻¹) ^ 2 * _ = _
    rw [inv_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hp.le]
    field_simp
  retained i := ((h _).mp (index_mem I i)).1
  bounded i := by
    change |excess R (index I i)| ≤ C
    exact abs_le.mpr ⟨by unfold excess; nlinarith [sq_nonneg ‖frequency R (index I i)‖],
      ((h _).mp (index_mem I i)).2⟩

def cut (E : Finset (Lattice d)) (f : Coeff d) : Coeff d :=
  ⟨fun p => if p ∈ E then f p else 0, by
    apply memℓp_gen
    apply summable_of_ne_finset_zero (s := E)
    intro i hi
    simp [hi]⟩

@[simp] theorem cut_at (E : Finset (Lattice d)) (f : Coeff d) (p : Lattice d) :
    cut E f p = if p ∈ E then f p else 0 := rfl

theorem high_cutoff (h : mid R t C I) {u : Coeff d}
    (hu : ∀ p, u p ≠ 0 → -t < excess R p) (p : Lattice d)
    (hp : (u - cut I u) p ≠ 0) : (u - cut I u) p = u p ∧ C ≤ excess R p := by
  by_cases hi : p ∈ I
  · simp [hi] at hp
  simp only [FunLike.coe_sub, Pi.sub_apply, cut_at, ite_eq_right hi, sub_zero] at hp ⊢
  exact ⟨trivial, (lt_of_not_ge (fun he => hi ((h p).mpr ⟨hu p hp,he⟩))).le⟩

end Packing.LowerTrials
