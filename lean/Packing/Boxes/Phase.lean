-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Scalar comparison hypotheses extracted from the high-frequency paper, version 2.
module
public import Packing.Core
public import Packing.Boxes.Trials
public import Packing.Boxes.Geometry

@[expose] public noncomputable section
open MeasureTheory Set Bornology Filter
open scoped Pointwise ENNReal Topology
namespace Packing.Boxes
variable {m : ℕ} {U : Set (X (m+1))} {v b k : ℝ}

open scoped RealInnerProductSpace symmDiff

/-- q trials at a strict cutoff, including q = 0. -/
def Strict (U : Set (X (m+1))) (q : ℕ) : Prop :=
  ∀ i < q, HeatDomain.eigenvalue U i < 1

def tube (S : Set (X m)) (R : ℝ) :=
  {x : X m | ∃ y ∈ frontier S, dist x y < R}

/-- Local plane condition (A2.5) with a signed distance given by a unit normal. -/
def FlatAt (S : Set (X m)) (R ρ : ℝ) (x : X m) : Prop :=
  ∃ (n : X m) (c : ℝ), ‖n‖ = 1 ∧ ∀ z ∈ Metric.ball x (2*R),
    (ρ/2 < ⟪z,n⟫ - c → z ∈ S) ∧ (⟪z,n⟫ - c < -ρ/2 → z ∉ closure S)

def Spaced (w : ℝ) (P : Finset (X m)) :=
  (P : Set (X m)).Pairwise fun z y => 3*w ≤ dist z y

def Good (S : Set (X m)) (w : ℝ) (z : X m) :=
  Metric.ball z 1 ⊆ S ∧ ∃ y ∈ frontier S, dist z y ≤ w

def Usable (S : Set (X m)) := IsOpen S ∧ IsBounded S ∧ Convex ℝ S

/-- The cost integrates the scalar index over 0 < s ≤ 2. -/
def cost (f : ℝ → ℝ) := ∫ s in Ioc 0 2, f s

/-- Scalar data for the empty-list index d_T in (A2.1), including the
exterior bound (A2.3) for convex sections. -/
structure Hemisphere (m : ℕ) where
  T : Set (X m) → ℝ → ℝ
  nonneg : ∀ S, Usable S → ∀ s > 0, 0 ≤ T S s
  anti : ∀ S, Usable S → AntitoneOn (T S) (Ioi 0)
  exterior : ∃ C : ℝ, 0 < C ∧ ∀ S, Usable S → ∀ s : ℝ, 0 < s → s ≤ 1/2 →
    T S s ≤ C * vol (tube S 1) * (1 + Real.log (1/s))^(m+3)
  empty : T ∅ = 0

/-- Intermediate covering estimate. Proved from strip localization in Double.lean
by packing translates in two independent directions for each exceptional class. -/
def CoverEstimate (T : Hemisphere m) : Prop :=
  ∀ s : ℝ, 0 < s → ∃ C : ℝ, 0 < C ∧ ∀ S, Usable S → ∀ (r : ℝ), 1 ≤ r →
    ∀ P : Finset (X m), (∀ x ∈ S, ∃ z ∈ P, dist x z ≤ r) →
      T.T S s ≤ C * P.card * r^(m-2)

/-- The finite comparison (A2.2) with the §A2 packet change costs. For strict
rank q take compact smooth trials and any fine mesh below their support margin δ.
Each coarse list is held fixed for N subintervals, with convex sampled sections.
The total charge for each coarse list is twice ε times its cardinality. -/
def PhaseComparison (w ε : ℝ) (speed : Set (X m) → Finset (X m) → ℝ) : Prop :=
  ∀ (U : Set (X (m+1))), IsOpen U → IsBounded U → U.Nonempty →
    ∀ (A : Frame m) (q : ℕ), Strict U q → ∃ δ : ℝ, 0 < δ ∧
    ∀ (a : ℕ → ℝ) (n N : ℕ) (d : ℝ), 0 < d → d < δ →
    (∀ i, a i + N*d = a (i+1)) → heights A U ⊆ Ioc (a 0) (a n) →
    ∀ P : ℕ → Finset (X m), (∀ i, Spaced w (P i)) →
    ∀ y : ℕ → ℕ → ℝ, (∀ i j, j < N → y i j ∈ Ioc (a i + j*d) (a i + ↑(j+1:ℕ)*d) ∧
      Convex ℝ (slice A U (y i j))) →
    Real.pi * q ≤ ∑ i ∈ Finset.range n,
      ((∑ j ∈ Finset.range N, d * speed (slice A U (y i j)) (P i)) + 2*ε*(P i).card)

lemma TrialPhase.representatives {w ε : ℝ} {speed : Set (X m) → Finset (X m) → ℝ}
    (h : TrialPhase w ε speed) : PhaseComparison w ε speed := by
  intro U ho hb hne A q hq
  obtain ⟨V,hV,hr⟩ := trials_of_strict ho hne hq
  obtain ⟨δ,hδ,hmargin⟩ := hV.margin ho A
  refine ⟨δ,hδ,?_⟩
  intro a n N d hd hd' ha hi P hP y hy
  have hproj : heights A U ⊆ Ioo (a 0) (a n) := by
    rw [← interior_Ioc]
    exact interior_maximal hi (heights_open ho A)
  rw [← hr]
  apply h U ho hb hne A V hV a n N d hd ha hproj P hP y
  intro i j hj
  exact ⟨(hy i j hj).2,hmargin _ _ (by simp [add_mul,hd']) _ (hy i j hj).1⟩

/-- Scalar consequences of §A2 for a fixed collar w+2 and tolerance τ.
The scalar functions B and tr satisfy the bounds below jointly. The phase
bound uses tr plus the integrated cost of B. The empty list gives T.T.
The insertion bounds use the refinement from A8.2. -/
structure Packets (T : Hemisphere m) (p w τ : ℝ) where
  ε : ℝ
  R : ℝ
  ρ : ℝ
  C : ℝ
  eps : 0 < ε ∧ ε < 1/8
  radius : 10 < R
  tolerance : 0 < ρ ∧ ρ < 1
  pos : 0 < C
  B : Set (X m) → Finset (X m) → ℝ → ℝ
  tr : Set (X m) → Finset (X m) → ℝ
  phase : TrialPhase w ε (fun S P => tr S P + cost (B S P))
  empty : ∀ S, B S ∅ = T.T S
  nonneg : ∀ S, Usable S → ∀ P, Spaced w P → ∀ s > 0, 0 ≤ B S P s
  anti : ∀ S, Usable S → ∀ P, Spaced w P → AntitoneOn (B S P) (Ioi 0)
  rank : ∀ S, Usable S → ∀ P, Spaced w P → ∀ s > 0, B S P s ≤ T.T S s + 3*P.card
  localize : ∀ S, Usable S → ∀ P, Spaced w P → (∀ z ∈ P, Good S w z) →
    ∀ Y : Set (X m), MeasurableSet Y → IsBounded Y →
      (∀ x ∈ tube S R, x ∉ Y → FlatAt S R ρ x) → B S P (4*τ*ε) ≤ C * vol Y
  trace : ∀ S, Usable S → ∀ P, Spaced w P → ∀ J : Finset (X m), J ⊆ P →
    (∀ z ∈ J, Good S w z) →
      tr S P ≤ Real.pi * L (m+1) * vol S - ε*p*J.card
  insert_low : ∀ S, Usable S → ∀ P, Spaced w P → ∀ J : Finset (X m), J ⊆ P →
    ∀ s : ℝ, 0 < s → s < 12*ε → B S P s ≤ B S J s + 3*((P.card : ℝ) - J.card)
  insert_high : ∀ S, Usable S → ∀ P, Spaced w P → ∀ J : Finset (X m), J ⊆ P →
    ∀ s : ℝ, 12*ε ≤ s → B S P s ≤ B S J (s/2)

def A2 (T : Hemisphere m) : Prop :=
  ∃ p : ℝ, 0 < p ∧ p ≤ 1 ∧ ∀ w : ℝ, 12 ≤ w → ∀ τ : ℝ, 0 < τ →
    Nonempty (Packets T p w τ)

/-- B1.1 at unit frequency in the given frame. W bounds the transverse
volume differences for shifts of length at most one. The axial shift t
also has absolute value at most one. -/
def B1 (m : ℕ) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (U : Set (X (m+1))), IsOpen U → IsBounded U →
    ∀ (A : Frame m) (W : ℝ),
    (∀ z : X m, ‖z‖ ≤ 1 → vol (U ∆ shift U (coord A (0,z))) ≤ W) →
    ∀ t : ℝ, |t| ≤ 1 →
      c * vol (U ∆ shift U (coord A (t,0))) - C * W ≤ L (m+1)*vol U - N U 1

/-- The local plane estimate of §8, proved in Plane.lean by a short-chord argument. -/
def PlaneExceptions (m : ℕ) (v : ℝ) : Prop :=
  ∀ (R ρ : ℝ), 10 < R → 0 < ρ → ρ < 1 → ∀ η : ℝ, 0 < η →
    ∃ K : ℝ, ∀ {b : ℝ}, K ≤ b → ∀ D : Sides m b, ∀ S, Usable S → Fits D S →
      v * D.size / 4 ≤ vol S → ∃ Y : Set (X m), MeasurableSet Y ∧ IsBounded Y ∧
        (∀ x ∈ tube S R, x ∉ Y → FlatAt S R ρ x) ∧ vol Y ≤ η * D.H

/-- A concrete integrable majorant for the logarithmic exterior bound. -/
lemma log_power_bound {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1/2) (n : ℕ) :
    (1+Real.log (1/s))^n ≤
      2^n*(Nat.factorial n : ℝ)*Real.exp (1/2)*s^(-(1/2) : ℝ) := by
  have hl := Real.log_nonneg ((one_le_div hs).mpr (by linarith : s ≤ 1))
  have h : 0 ≤ (1+Real.log (1/s))/2 := by linarith
  have hh := Real.pow_div_factorial_le_exp _ h n
  have he : Real.exp ((1+Real.log (1/s))/2) = Real.exp (1/2)*s^(-(1/2) : ℝ) := by
    rw [Real.rpow_def_of_pos hs,← Real.exp_add, one_div, Real.log_inv]
    congr 1
    ring
  rw [he,div_pow, div_le_iff₀ (by positivity), div_le_iff₀ (by positivity)] at hh
  linarith

variable {T : Hemisphere m} {p w τ : ℝ} {S : Set (X m)} {P : Finset (X m)}

lemma Hemisphere.majorant (T : Hemisphere m) :
    ∃ g : ℝ → ℝ, IntegrableOn g (Ioc 0 2) ∧ ∀ S, Usable S →
      ∀ s > 0, T.T S s ≤ g s * vol (tube S 1) := by
  obtain ⟨C,hC,he⟩ := T.exterior
  let n := m+3
  let a := 2^n*(Nat.factorial n : ℝ)*Real.exp (1/2)
  let d := (1+Real.log (1/(1/2)))^n
  have hi : IntegrableOn (fun s : ℝ => s^(-(1/2) : ℝ)) (Ioc 0 2) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0:ℝ) ≤ 2)).mp
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num))
  have hd : IntegrableOn (fun _ : ℝ => d) (Ioc 0 2) := integrableOn_const measure_Ioc_lt_top.ne
  refine ⟨fun s => C*(a*s^(-(1/2) : ℝ)+d), ((hi.const_mul a).add hd).const_mul C, ?_⟩
  intro S hs s hpos
  have hv : 0 ≤ vol (tube S 1) := ENNReal.toReal_nonneg
  rw [mul_right_comm C]
  rcases le_total s (1/2) with h|h
  · apply (he _ hs _ hpos h).trans
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg hC.le hv)
    have hlog := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 1/(1/2))
    exact (log_power_bound hpos h n).trans (le_add_of_nonneg_right (by unfold d; positivity))
  · apply (T.anti S hs (show (0:ℝ) < 1/2 by norm_num) hpos h).trans
    apply (he _ hs _ (by norm_num) le_rfl).trans
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by unfold a; positivity))
      (mul_nonneg hC.le hv)

lemma index_measurable {f : ℝ → ℝ} (hf : AntitoneOn f (Ioi 0)) :
    AEStronglyMeasurable f (volume.restrict (Ioc 0 2)) := by
  have h : Antitone (fun x : Ioc (0 : ℝ) 2 => f x) :=
    fun x y h => hf x.2.1 y.2.1 h
  exact (aemeasurable_restrict_of_measurable_subtype measurableSet_Ioc
    h.measurable).aestronglyMeasurable

lemma Hemisphere.integ (T : Hemisphere m) (S) (hs : Usable S) :
    IntegrableOn (T.T S) (Ioc 0 2) := by
  obtain ⟨g,hg,hg'⟩ := T.majorant
  apply (hg.mul_const (vol (tube S 1))).mono' (index_measurable (T.anti S hs))
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s h
  rw [Real.norm_eq_abs, abs_of_nonneg (T.nonneg S hs s h.1)]
  exact hg' S hs s h.1

lemma Packets.integ (F : Packets T p w τ) (S) (hs : Usable S) (P) (hp : Spaced w P) :
    IntegrableOn (F.B S P) (Ioc 0 2) := by
  have hc : IntegrableOn (fun _ : ℝ => (3:ℝ)*P.card) (Ioc 0 2) :=
    integrableOn_const measure_Ioc_lt_top.ne
  apply ((T.integ _ hs).add hc).mono' (index_measurable (F.anti S hs P hp))
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s h
  rw [Real.norm_eq_abs, abs_of_nonneg (F.nonneg S hs P hp s h.1)]
  exact F.rank S hs P hp s h.1

end Packing.Boxes
