-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - The vertical field and its affine cut on the original drum, §5.
module
public import Packing.Core
public import Packing.Pairing
public import Packing.Product.Lifting

@[expose] public noncomputable section
open MeasureTheory Set Filter
open scoped RealInnerProductSpace ContDiff
namespace Packing.FiberChord
open Packing.Product
variable {n r m : ℕ} {P : Drum n r} {C : ℝ}

/-- Horizontal and vertical coordinate projections before dilation. -/
def hor (n r : ℕ) : X (n+r) →L[ℝ] X n :=
  LinearMap.toContinuousLinearMap {
    toFun := fun z => WithLp.toLp 2 (fun i => z (Fin.castAdd r i))
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }

def ver (n r : ℕ) : X (n+r) →L[ℝ] X r :=
  LinearMap.toContinuousLinearMap {
    toFun := fun z => WithLp.toLp 2 (fun j => z (Fin.natAdd n j))
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }

@[simp] theorem hor_apply (z : X (n+r)) (i : Fin n) :
    hor n r z i = z (Fin.castAdd r i) := rfl

@[simp] theorem ver_apply (z : X (n+r)) (j : Fin r) :
    ver n r z j = z (Fin.natAdd n j) := rfl

theorem ver_norm (z : X (n+r)) : ‖ver n r z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, ver_apply]
  rw [Fin.sum_univ_add]
  exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem ver_deriv {z : X (n+r)} (hz : hor n r z = 0)
    (u : X (n+r) → ℝ) (x : X (n+r)) :
    ⟪gradY n r u x, ver n r z⟫ = fderiv ℝ u x z := by
  have h : z = ∑ j : Fin r, z (Fin.natAdd n j) •
      EuclideanSpace.single (Fin.natAdd n j) (1 : ℝ) := by
    have apply_sum (f : Fin r → X (n+r)) (a : Fin (n+r)) :
        (∑ j, f j) a = ∑ j, f j a :=
      map_sum (PiLp.proj 2 (fun _ => ℝ) a : X (n+r) →L[ℝ] ℝ) f _
    ext i
    rw [apply_sum]
    refine Fin.addCases ?_ ?_ i
    · intro a
      have hza : z (Fin.castAdd r a) = 0 := congrArg (fun v : X n => v a) hz
      have hne (j : Fin r) : Fin.castAdd r a ≠ Fin.natAdd n j := by
        intro he
        have ha : a.val = n + j.val := congrArg Fin.val he
        omega
      simp [hza, hne]
    · intro b
      simp [PiLp.single_apply]
  conv_rhs => rw [h, map_sum]
  simp [PiLp.inner_apply, gradY]

/-- Realize a field on the restricted measure, retaining its representative. -/
def restrictField (P : Drum n r) {V : X (n+r) → X r} (hV : MemLp V 2) : VField n r P.F :=
  (hV.restrict P.F).toLp V

theorem restrict_norm {V : X (n+r) → X r} (hV : MemLp V 2) :
    ‖restrictField P hV‖ ^ 2 ≤ ∫ z, ‖V z‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine le_trans (le_of_eq ?_) (setIntegral_le_integral (s := P.F)
    hV.norm.integrable_sq (ae_of_all _ fun _ => sq_nonneg _))
  apply integral_congr_ae
  filter_upwards [(hV.restrict P.F).coeFn_toLp] with z hz
  rw [real_inner_self_eq_norm_sq]
  exact congrArg (fun a => ‖a‖ ^ 2) hz

variable {U : Fin m → Set (X (n+r))} {v : Fin m → X (n+r)}

theorem vec_vertical (hu : pieces P.F U v) (hv : vertical n r v)
    (b : Fin m → X (n+r) → ℝ) (z : X (n+r)) :
    hor n r (Lines.vec U v b z) = 0 := by
  by_cases hz : ∃ i, z ∈ U i
  · obtain ⟨i,hi⟩ := hz
    rw [Lines.vec_on hu b hi, map_smul]
    have h : hor n r (v i) = 0 := by ext j; exact hv i j
    rw [h, smul_zero]
  · push Not at hz
    simp [Lines.vec,hz]

theorem vec_off (hu : pieces P.F U v) (b : Fin m → X (n+r) → ℝ)
    {z : X (n+r)} (hz : z ∉ P.F) : Lines.vec U v b z = 0 ∧ Lines.scal U b z = 0 := by
  rw [hu.2.2, mem_iUnion] at hz
  push Not at hz
  simp [Lines.vec,Lines.scal,hz]

def fullField (U : Fin m → Set (X (n+r))) (v : Fin m → X (n+r)) :=
  Lines.vec U v fun i => Lines.full (U i) (v i)

theorem full_mem (hu : pieces P.F U v) :
    MemLp (ver n r ∘ fullField U v) 2 :=
  (ver n r).comp_memLp' (Lines.split_field hu).2.1

theorem full_div (hu : pieces P.F U v) (hv : vertical n r v) :
    DivOne n r P.F (restrictField P (full_mem hu)) := by
  intro u
  rw [L2.inner_def, ← Lines.unit hu u]
  refine Eq.trans ?_ (setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := P.F) (fun z hz => by rw [(vec_off hu _ hz).1, map_zero]))
  apply integral_congr_ae
  filter_upwards [grad_ae u, ((full_mem hu).restrict P.F).coeFn_toLp] with z hz h
  rw [hz]
  change ⟪_, ((full_mem hu).restrict P.F).toLp _ z⟫ = _
  rw [h]
  exact ver_deriv (vec_vertical hu hv _ z) _ _

/-- Keep the support and direction in addition to the estimates in Lines.split_field. -/
structure Cut (P : Drum n r) (H : X (n+r) → X (n+r)) (B t : ℝ) where
  G : X (n+r) → X (n+r)
  g : X (n+r) → ℝ
  off : ∀ z ∉ P.F, G z = 0 ∧ g z = 0
  vert : ∀ z, hor n r (G z) = 0
  intG : Integrable G
  memG : MemLp G 2
  intg : Integrable g
  memg : MemLp g 2
  weak : ∀ φ : X (n+r) → ℂ, ContDiff ℝ 1 φ →
    (∫ z, fderiv ℝ φ z (G z)) = -(∫ z, g z • φ z)
  rem : (∫ z, ‖H z - G z‖ ^ 2) ≤ B / t
  energy : (∫ z, g z ^ 2) ≤ t * B

open Lines in
theorem cut_exists (hu : pieces P.F U v) (hv : vertical n r v) {t : ℝ} (ht : 0 < t) :
    Nonempty (Cut P (fullField U v) (chords U v) t) := by
  have hf (i) := full_control (hu.1 i).1 (hu.1 i).2.1 (hu.1 i).2.2
  have hc (i) := cut_control (hu.1 i).1 (hu.1 i).2.1 (hu.1 i).2.2 ht
  have hg (i) := slope_control (hu.1 i).1 (hu.1 i).2.1 (hu.1 i).2.2 ht
  obtain ⟨h₁,h₂⟩ := vec_Lp hu hc
  obtain ⟨h₃,h₄⟩ := scal_Lp hu hg
  refine ⟨_,_,fun z hz => ⟨(vec_off hu _ hz).1,(vec_off hu _ hz).2⟩,
    vec_vertical hu hv _, h₁,h₂,h₃,h₄,?_,?_,?_⟩
  · intro φ hφ
    rw [vec_integral hu hc hφ, scal_integral hu hg hφ.continuous, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ =>
      cut_pair (hu.1 i).1 (hu.1 i).2.1 (hu.1 i).2.2 ht φ hφ
  · simp_rw [fullField, vec_sub]
    rw [vec_sq hu (fun i => (hf i).sub (hc i)), chords, Finset.sum_div]
    exact Finset.sum_le_sum fun i _ =>
      remainder_sq (hu.1 i).1 (hu.1 i).2.1 (hu.1 i).2.2 ht
  · rw [scal_sq hu hg, chords, Finset.mul_sum]
    exact le_of_eq (Finset.sum_congr rfl fun i _ =>
      slope_sq (hu.1 i).1 (hu.1 i).2.1 (hu.1 i).2.2 ht)

end Packing.FiberChord
