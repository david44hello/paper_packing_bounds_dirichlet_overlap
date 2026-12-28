-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Section 3. Torus forms and the phase estimate used for Lemma 3.2.
module
public import Packing.Stability.Optimization

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal Asymptotics ContDiff
namespace Packing.Stability
open Classical
variable {d : ℕ} {F S : Set (X d)} {M : ℝ} {U : X d → ℝ}

/- Strict index bounds are universal over finite-dimensional negative spaces.
We use the trigonometric polynomial form core, with Haar probability measure. -/
abbrev Lattice (d : ℕ) := Fin d → ℤ
abbrev Modes (d : ℕ) := Lattice d →₀ ℂ
abbrev Block (n : ℕ) := Fin n → ℂ

def wave (R : ℝ) (n : Lattice d) : X d :=
  WithLp.toLp 2 fun i => 2 * Real.pi / R * (n i : ℝ)

def transverse (p : X d) : X d :=
  WithLp.toLp 2 fun i => if i.val = 0 then 0 else p i

def axial (d : ℕ) (s : ℝ) : X d :=
  WithLp.toLp 2 fun i => if i.val = 0 then s else 0

def deviation (p : X d) : ℝ := |‖p‖ ^ 2 - 1|

def weight (d : ℕ) (b s : ℝ) : ℝ :=
  if 1 ≤ s then s else if d = 2 then
    s * ((b / s) ^ ((1:ℝ)/8) + 1 / logFactor b) / 2 else s / logFactor b

def retained (R b : ℝ) (u : Modes d) : Prop :=
  ∀ n ∈ u.support, b ≤ deviation (wave R n)

/-- P is a smooth function of the squared transverse norm. -/
structure Cutoffs where
  P : ℝ → ℝ
  smooth : ContDiff ℝ ∞ P
  rangeP : ∀ t, P t ∈ Icc (0 : ℝ) 1
  near : ∀ t, t ≤ (1/4 : ℝ)^2 → P t = 1
  far : ∀ t, (3/8 : ℝ)^2 ≤ t → P t = 0
  K : SchwartzMap ℝ ℝ
  positive : ∀ x, 0 ≤ K x
  probability : (∫ x, K x) = 1
  band : ∀ ξ : ℝ, 1/8 < |ξ| → (∫ x, (K x : ℂ) * Complex.exp (-Complex.I * ξ * x)) = 0

def variation (κ : Cutoffs) := ∫ x, |deriv κ.K x|

/-- The representative on the fundamental cell is extended periodically. -/
def wrap (R : ℝ) (x : X d) : X d :=
  WithLp.toLp 2 fun i => R * Int.fract (x i / R)

def smoothField (κ : Cutoffs) (R : ℝ) (f : X d → ℝ) (x : X d) :=
  ∫ y : ℝ, κ.K y * f (wrap R (x - axial d y))

def poly (R : ℝ) (p : X d → ℝ) (u : Modes d) (x : X d) :=
  ∑ n ∈ u.support, (p (wave R n) : ℂ) * u n *
    Complex.exp (Complex.I * (inner ℝ (wave R n) x : ℝ))

def average (R : ℝ) (f : X d → ℝ) := (∫ x in cube d R, f x) / R^d

def potentialForm (R : ℝ) (U : X d → ℝ) (u : Modes d) :=
  average R (fun x => U x * ‖poly R (fun _ => 1) u x‖ ^ 2)

def perturbation (κ : Cutoffs) (R : ℝ) (f : X d → ℝ) (u : Modes d) :=
  average R (fun x => smoothField κ R f x *
    ‖poly R (fun p => κ.P (‖transverse p‖ ^ 2)) u x‖ ^ 2)

def freeForm (R : ℝ) (u : Modes d) :=
  ∑ n ∈ u.support, (‖wave R n‖ ^ 2 - 1) * ‖u n‖ ^ 2

def weightForm (R b : ℝ) (u : Modes d) :=
  ∑ n ∈ u.support, weight d b (deviation (wave R n)) * ‖u n‖ ^ 2

/-- The doubled attractive field allows direct use at coupling l/2 in Lemma 3.3. -/
def fullForm (κ : Cutoffs) (R l : ℝ) (f U : X d → ℝ) (u : Modes d) :=
  freeForm R u + l * perturbation κ R f u - 2 * potentialForm R U u

def shiftedForm (κ : Cutoffs) (R l b δ : ℝ) (f U : X d → ℝ) (u : Modes d) :=
  freeForm R u - δ * weightForm R b u + l * perturbation κ R f u - potentialForm R U u

def Negative (Q : Modes d → ℝ) (V : Submodule ℂ (Modes d)) : Prop :=
  Module.Finite ℂ V ∧ ∀ u ∈ V, u ≠ 0 → Q u < 0

def IndexLE (Q : Modes d → ℝ) (A : Modes d → Prop) (B : ℝ) : Prop :=
  ∀ V : Submodule ℂ (Modes d), Negative Q V → (∀ u ∈ V, A u) →
    (Module.finrank ℂ V : ℝ) ≤ B

def freeTrace (d : ℕ) (R : ℝ) : ℝ :=
  (∑' n : Lattice d, if (∀ i : Fin d, i.val = 0 → n i = 0) then
      Real.sqrt (1 - ‖wave R n‖ ^ 2) else 0) / R ^ (d-1)

def cutoffTrace (d : ℕ) (κ : Cutoffs) (R : ℝ) : ℝ :=
  (∑' n : Lattice d, if (∀ i : Fin d, i.val = 0 → n i = 0) then
      κ.P (‖wave R n‖ ^ 2) ^ 2 else 0) / R ^ (d-1)

/-- Transverse trace estimates for the chosen cutoffs, proved in FreeTrace. -/
def TraceLimits (d : ℕ) (κ : Cutoffs) (β : ℝ) : Prop :=
  Tendsto (freeTrace d) atTop (𝓝 (Real.pi * L d)) ∧
    ∀ᶠ R in atTop, β ≤ cutoffTrace d κ R

/-- Phase estimates in §§3.1 and 3.3, including the cut and the metric variation
estimate. The two natural numbers bound the inner and outer negative indices.
The phase comparison here uses the high-frequency paper, version 2 §2.3 and Proposition 2.3. -/
def PhaseCosts (d : ℕ) (κ : Cutoffs) (A : ℝ) : Prop :=
  ∀ M : ℝ, 0 < M → ∃ C : ℝ, 0 < C ∧
  ∀ l τ ε : ℝ, l ∈ Ioo (0 : ℝ) (1/8) → τ ∈ Ioo (0 : ℝ) (1/4) → 0 < ε →
  ∀ᶠ R in atTop, ∀ f U : X d → ℝ, Potential (cube d R) f 1 → Potential (cube d R) U M →
    ∀ V, Negative (fullForm κ R l f U) V →
    ∃ i j : ℕ, Module.finrank ℂ V ≤ i + j ∧
      Real.pi * (i / (R^d : ℝ)) ≤ freeTrace d R + ε -
        l * (cutoffTrace d κ R * average R f / 2) +
        A * l * (cutoffTrace d κ R * variation κ * average R f) + C * average R U ∧
      j / (R^d : ℝ) ≤ C * (τ + average R U) + ε

def FullEstimate (d : ℕ) (κ : Cutoffs) (a : ℝ) : Prop :=
  ∀ M : ℝ, 0 < M → ∃ C : ℝ, 0 < C ∧
  ∀ l ε : ℝ, l ∈ Ioo (0 : ℝ) (1/8) → 0 < ε →
  ∀ᶠ R in atTop, ∀ f U : X d → ℝ, Potential (cube d R) f 1 → Potential (cube d R) U M →
    IndexLE (fullForm κ R l f U) (fun x => x ∈ Set.univ)
      ((L d - a * l * average R f + C * average R U + ε) * R^d)

/-- Lemma 3.2 in strict variational form. The threshold for R is uniform in f. -/
def Soft (d : ℕ) (κ : Cutoffs) (a : ℝ) : Prop :=
  ∀ l ε : ℝ, l ∈ Ioo (0 : ℝ) (1/8) → 0 < ε →
  ∀ᶠ R in atTop, ∀ f : X d → ℝ, Potential (cube d R) f 1 →
    IndexLE (fun u => freeForm R u + l * perturbation κ R f u) (fun x => x ∈ Set.univ)
      ((L d - a * l * average R f + ε) * R^d)


theorem mean_nonneg {R : ℝ} (hr : 0 < R) (hu : Potential (cube d R) U M) :
    0 ≤ average R U := div_nonneg hu.nonneg (pow_nonneg hr.le _)

theorem full_estimate {κ : Cutoffs} {A β : ℝ} (hβ : 0 < β)
    (ht : TraceLimits d κ β) (hp : PhaseCosts d κ A) (hk : A * variation κ ≤ 1/4) :
    FullEstimate d κ (β / (4 * Real.pi)) := by
  intro M hM
  obtain ⟨C,hC,h⟩ := hp M hM
  have hπ := Real.pi_pos
  refine ⟨C / Real.pi + C, by positivity, ?_⟩
  intro l ε hl he
  let τ := min (ε / 4 / C) (1/8)
  have htau : τ ∈ Ioo (0 : ℝ) (1/4) :=
    ⟨by unfold τ; positivity, (min_le_right _ _).trans_lt (by norm_num)⟩
  have hτ : C * τ ≤ ε / 4 := (le_div_iff₀' hC).mp (min_le_left _ _)
  filter_upwards [h l τ (ε / 4) hl htau (by positivity), ht.2, eventually_gt_atTop 0,
    ht.1.eventually (gt_mem_nhds (lt_add_of_pos_right _ (show 0 < ε / 4 by positivity)))]
      with R hphase hb hr hfree
  intro f U hf hu V hV _
  obtain ⟨i,j,hij,hi,hj⟩ := hphase f U hf hu V hV
  have hf' := mean_nonneg hr hf
  have hz := mul_nonneg hl.1.le hf'
  have hb' := hβ.trans_le hb
  have hvar := mul_le_mul_of_nonneg_right hk (mul_nonneg hb'.le hz)
  have hsave := mul_le_mul_of_nonneg_right hb hz
  have houter : (j : ℝ) / R^d ≤ C * average R U + ε / 2 := by linarith only [hτ,hj]
  have hinner : (i : ℝ) / R^d ≤ L d - β / (4 * Real.pi) * l * average R f +
      C / Real.pi * average R U + ε / 2 := by
    apply le_of_mul_le_mul_left _ hπ
    have hp1 := mul_le_mul_of_nonneg_right (show 1 ≤ Real.pi by linarith [Real.pi_gt_three]) he.le
    have heq : Real.pi * (L d - β / (4 * Real.pi) * l * average R f +
        C / Real.pi * average R U + ε / 2) =
        Real.pi * L d - β * l * average R f / 4 + C * average R U + Real.pi * ε / 2 := by
      field_simp
    rw [heq]
    linarith only [hi, hvar, hsave, hfree, hp1]
  have hdim : (Module.finrank ℂ V : ℝ) ≤ i + (j : ℝ) := by exact_mod_cast hij
  apply (div_le_iff₀ (pow_pos hr d)).mp
  refine (div_le_div_of_nonneg_right hdim (pow_nonneg hr.le _)).trans ?_
  rw [add_div]
  linarith only [hinner, houter]

/-- Lemma 3.2 from the phase estimates, with an explicit dimensional coefficient. -/
theorem soft_of_trace {κ : Cutoffs} {A β : ℝ} (hβ : 0 < β) (ht : TraceLimits d κ β)
    (hp : PhaseCosts d κ A) (hk : A * variation κ ≤ 1/4) :
    Soft d κ (β / (4 * Real.pi)) := by
  obtain ⟨_,_,h⟩ := full_estimate hβ ht hp hk 1 one_pos
  intro l ε hl hε
  filter_upwards [h l ε hl hε] with R hR
  intro f hf
  have hz : ∀ u : Modes d, potentialForm R 0 u = 0 := by
    intro u
    simp [potentialForm, average]
  have hav : average R (0 : X d → ℝ) = 0 := by simp [average]
  have eq : fullForm κ R l f 0 = fun u => freeForm R u + l * perturbation κ R f u := by
    ext u
    simp only [fullForm, hz, mul_zero, sub_zero]
  simpa only [eq, hav, mul_zero, add_zero] using
    hR f 0 hf (Potential.zero _ zero_le_one)

end Packing.Stability
