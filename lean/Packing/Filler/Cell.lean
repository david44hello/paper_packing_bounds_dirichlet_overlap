-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Restore the free modes and reduced Taylor rows and subtract the lower count on each filler.
module
public import Packing.Core
public import Packing.Filler.Recovery
public import Packing.Filler.Sphere
public import Packing.Filler.Lower

@[expose] public noncomputable section
open MeasureTheory Set
namespace Packing.Filler

variable {d m K : ℕ} {C H A γ b t : ℝ}

/-- Intended instantiation is Packing.Stability.potentialCount. -/
abbrev Count (d : ℕ) := Set (X d) → ℝ → (X d → ℝ) → ℝ

structure Cell (d : ℕ) where
  Q : Set (X d)
  U : Set (X d)
  G : Set (X d)
  W : X d → ℝ
  boxes : ℕ

def Cell.mass (Z : Cell d) := ∫ x in Z.U, Z.W x

structure Cell.Local (Z : Cell d) (A b : ℝ) : Prop where
  cube : ∃ R : ℝ, 0 < R ∧ ∃ φ : X d ≃ᵢ X d, Z.Q = φ '' Packing.cube d R
  bounded : Bornology.IsBounded Z.Q
  op : IsOpen Z.U
  outer : IsOpen Z.G
  inner : Z.U ⊆ Z.Q
  sub : Z.G ⊆ Z.Q
  disjoint : Disjoint Z.U Z.G
  measurable : AEStronglyMeasurable Z.W (volume.restrict Z.U)
  potential : ∀ᵐ x ∂volume.restrict Z.U, Z.W x ∈ Icc 0 (A / b ^ 2)

structure Cell.Valid (Z : Cell d) (A b : ℝ) : Prop extends Z.Local A b where
  cover : ∃ c : Fin Z.boxes → X d, ∀ᵐ x ∂volume.restrict Z.U, Z.W x ≠ 0 →
    ∃ i : Fin Z.boxes, ∀ j : Fin d, |x j - c i j| ≤ b / 2

theorem Cell.Valid.mass {Z : Cell d} (h : Z.Valid A b) : 0 ≤ Z.mass :=
  integral_nonneg_of_ae (h.potential.mono fun _ hx => hx.1)

def charge (t : ℝ) (F : Set (X d)) (P : Fin m → Set (X d)) (e : Fin m → X d) :=
  min (psi d t * torsion F) (chordRate d t * chords P e)

def cutoff (γ t : ℝ) := 1 - (1 + γ) * t

theorem cutoff_range (hg : 0 < γ) (hg' : γ < 1 / 4) (ht : 0 < t)
    (ht' : t < 1 / 32) : 1 / 2 ≤ cutoff γ t ∧ cutoff γ t ≤ 1 - t := by
  unfold cutoff
  constructor <;> nlinarith

/-- A finite list accounts for the space after imposing the free frequency and
Taylor conditions. The copy count is the number of cubes on the large torus.
The two output bounds concern the same list. No exterior torsion or chord
term occurs in them. -/
structure Trial (D : Count d) (Z : Cell d) (P : Fin m → Set (X d)) (e : Fin m → X d)
    (K R : ℕ) (C H γ t ε : ℝ) where
  copies : ℕ
  pos : 0 < copies
  J : ℕ
  states : Fin J → State
  band : Band
  valid : ∀ j, Valid γ (states j)
  size : copies * (D Z.U 1 Z.W + N Z.G (cutoff γ t)) ≤
    copies * (density d (1 - t) * vol Z.Q + ε + R * (Z.boxes : ℝ)) + J
  moments : Moments band C t
  errors : BesselErrors band H (width d K) K (copies * Z.mass) states
  torsionTrace : (∑ j, (states j).output) ≤ copies * C * t * (psi d t * torsion Z.U)
  chordTrace : (∑ j, (states j).output) ≤ copies * C * t * (chordRate d t * chords P e)

/-- Intermediate estimate proved in Torus.lean by periodic_trials. The
spatial Taylor rows can be annihilated in any common finite dimensional
space containing them. The argument below constructs this space. -/
def PeriodicTrials (d : ℕ) (D : Count d) (A : ℝ) : Prop :=
  ∀ γ : ℝ, 0 < γ → γ < 1 / 4 →
  ∃ C H : ℝ, 0 < C ∧ 1 ≤ H ∧ ∀ K : ℕ, 1 ≤ K → 1 ≤ width d K →
    H * width d K ≤ K →
    ∀ (V : Submodule ℂ (Sphere.S (d - 1) → ℂ)), Module.Finite ℂ V →
    (∀ (a : ℂ) (v : Fin (d - 1) → ℂ), (fun x => taylor K (Sphere.linear a v x)) ∈ V) →
    ∀ {m : ℕ} (Z : Cell d) (P : Fin m → Set (X d)) (e : Fin m → X d),
      Z.Valid A (width d K) → pieces Z.U P e →
      ∀ t : ℝ, 0 < t → t < 1 / 32 → ∀ ε : ℝ, 0 < ε →
        Nonempty (Trial D Z P e K (Module.finrank ℂ V) C H γ t ε)

def errCost (C H : ℝ) := 16 * ((H ^ 2 + 4) * C)
def fieldCost (C γ : ℝ) := 48 / γ ^ 2 * C

private theorem trial_estimate {D : Count d} {Z : Cell d} {P : Fin m → Set (X d)}
    {e : Fin m → X d} {ε : ℝ} {R : ℕ} (hC : 0 < C) (hg : 0 < γ) (hg' : γ < 1 / 4)
    (ht : 0 < t) (hK : 1 ≤ K) (hb : 1 ≤ width d K) (hk : H * width d K ≤ K)
    (he : err H (width d K) K ^ 2 * Real.log (2 / t) ≤ 4) (hz : Z.Valid A (width d K))
    (hr : R ≤ 2 * K ^ (d - 1)) (v : Trial D Z P e K R C H γ t ε) :
    D Z.U 1 Z.W + N Z.G (cutoff γ t) ≤
      density d (1 - t) * vol Z.Q + 2 * (K : ℝ) ^ (d - 1) * Z.boxes +
      errCost C H * width d K ^ 2 * Z.mass + fieldCost C γ * t * charge t Z.U P e + ε := by
  have hn : (0 : ℝ) < v.copies := by exact_mod_cast v.pos
  have hR : (R : ℝ) ≤ 2 * (K : ℝ) ^ (d - 1) := by exact_mod_cast hr
  have h1 := error_trace hK hb hk he hC.le (mul_nonneg hn.le hz.mass) v.moments v.errors
  have h2 : (∑ j, (v.states j).output) ≤ v.copies * C * t * charge t Z.U P e := by
    rw [charge, mul_min_of_nonneg _ _ (by positivity)]
    exact le_min v.torsionTrace v.chordTrace
  have hj := (count_states hg hg' v.states v.valid).trans
    (add_le_add (mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 16))
      (mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 48 / γ ^ 2)))
  have h3 := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hR (Nat.cast_nonneg (α := ℝ) Z.boxes)) hn.le
  apply le_of_mul_le_mul_left _ hn
  unfold errCost fieldCost
  linarith only [v.size, hj, h3]

/-- A single cube, after restoring removed directions, dividing by the number
of copies, taking the large torus limit and subtracting the lower count. -/
def CellEstimate (D : Count d) (A C H γ : ℝ) : Prop :=
  ∀ K : ℕ, 1 ≤ K → 1 ≤ width d K → H * width d K ≤ K →
    ∀ {m : ℕ} (Z : Cell d) (P : Fin m → Set (X d)) (e : Fin m → X d),
      Z.Valid A (width d K) → pieces Z.U P e →
      ∀ t : ℝ, 0 < t → t < 1 / 32 →
      err H (width d K) K ^ 2 * Real.log (2 / t) ≤ 4 →
      D Z.U 1 Z.W ≤ density d (1 - t) * vol Z.Q - density d (cutoff γ t) * vol Z.G +
        lowerCost d * loss Z.G + 2 * (K : ℝ) ^ (d - 1) * Z.boxes +
        errCost C H * width d K ^ 2 * Z.mass + fieldCost C γ * t * charge t Z.U P e

theorem cell_estimate (hd : 2 ≤ d) (hh : H81) {D : Count d} (h : PeriodicTrials d D A)
    (hg : 0 < γ) (hg' : γ < 1 / 4) :
    ∃ C H : ℝ, 0 < C ∧ 1 ≤ H ∧ CellEstimate D A C H γ := by
  obtain ⟨C, H, hC, hH, hj⟩ := h γ hg hg'
  refine ⟨C, H, hC, hH, ?_⟩
  intro K hK hb hk m Z P e hz hp t ht ht' he
  have hcut := cutoff_range hg hg' ht ht'
  have hl := lower_count hh (by omega : 1 ≤ d) hz.outer (hz.bounded.subset hz.sub)
    hcut.1 (by linarith [hcut.2])
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨v⟩ := hj K hK hb hk (Sphere.reduced (d - 1) K) inferInstance
    (fun a u => Sphere.taylor_mem a u K) Z P e hz hp t ht ht' ε hε
  have hv := trial_estimate hC hg hg' ht hK hb hk he hz (Sphere.rank (d - 1) K) v
  linarith only [hl, hv]

end Packing.Filler
