-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Derive both Bessel estimates and the lattice Hilbert Schmidt sum over frequency differences.
module
public import Packing.Core
public import Packing.Filler.Fourier

@[expose] public noncomputable section
open MeasureTheory Set
namespace Packing.Filler

open scoped InnerProductSpace lp
variable {d J K : ℕ} {C H R γ t b M I : ℝ} {E : Finset (Lattice d)}
  {v : Fin J → Vector R γ t E}

def invWeight (R t : ℝ) (p : Lattice d) := (1 + |excess R p| / t)⁻¹
def angularSum (R t : ℝ) (E : Finset (Lattice d)) (l : Lattice d) :=
  ∑ p ∈ E, invWeight R t (p - l)

/-- Fourier divergence identity on the U copies only. K₀ is the scalar
divergence coefficient. The normalized rows represent the output functional
on the shifted orthonormal input. -/
structure FieldRows (v : Fin J → Vector R γ t E) (K₀ : Lattice d → ℂ) where
  row : Lattice d → Coeff d
  reproduce : ∀ j p, p ∈ E →
    ‖(v j).f p‖ ^ 2 / (v j).μ = ‖⟪(v j).w, row p⟫_ℂ‖ ^ 2
  entry : ∀ p ∈ E, ∀ q, row p q ≠ 0 →
    -t < excess R q ∧ shiftM R γ t q * ‖row p q‖ ^ 2 = t * ‖K₀ (p - q)‖ ^ 2

/-- A finite-subset version avoids imposing any summability assumption
on the divergence coefficients by themselves. -/
def WeightedSum (R t : ℝ) (E : Finset (Lattice d)) (K₀ : Lattice d → ℂ) (M : ℝ) :=
  ∀ s : Finset (Lattice d), ∑ l ∈ s, ‖K₀ l‖ ^ 2 * angularSum R t E l ≤ M

theorem compare_weights (ht : 0 < t) (hg : 0 < γ) (hg' : γ < 1 / 4)
    {q : Lattice d} (h : -t < excess R q) :
    γ * (t + |excess R q|) ≤ 8 * shiftM R γ t q := by
  unfold shiftM
  rcases le_total 0 (excess R q) with hq | hq
  · rw [abs_of_nonneg hq]
    nlinarith
  · rw [abs_of_nonpos hq]
    nlinarith [mul_pos hg (show 0 < t + excess R q by linarith)]

theorem FieldRows.entry_bound {K₀ : Lattice d → ℂ} (r : FieldRows v K₀)
    (ht : 0 < t) (hg : 0 < γ) (hg' : γ < 1 / 4) (p) (hp : p ∈ E) (l : Lattice d) :
    ‖r.row p (p - l)‖ ^ 2 ≤ 8 / γ * ‖K₀ l‖ ^ 2 * invWeight R t (p - l) := by
  unfold invWeight
  by_cases hz : r.row p (p - l) = 0
  · rw [hz, norm_zero, zero_pow (by decide : 2 ≠ 0)]
    positivity
  obtain ⟨h, he⟩ := r.entry p hp (p - l) hz
  rw [sub_sub_cancel] at he
  have hw := compare_weights ht hg hg' h
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hw (sq_nonneg ‖r.row p (p - l)‖), he]

theorem FieldRows.trace {K₀ : Lattice d → ℂ} (r : FieldRows v K₀)
    (ht : 0 < t) (hg : 0 < γ) (hg' : γ < 1 / 4)
    (hk : WeightedSum R t E K₀ M) :
    (∑ p ∈ E, ‖r.row p‖ ^ 2) ≤ 8 / γ * M := by
  have hp (p) : HasSum (fun l => ‖r.row p (p - l)‖ ^ 2) (‖r.row p‖ ^ 2) :=
    (Equiv.subLeft p).hasSum_iff.mpr (parseval (r.row p))
  have hh := hasSum_sum (s := E) (fun p _ => hp p)
  rw [← hh.tsum_eq]
  apply Real.tsum_le_of_sum_le
  · exact fun l => Finset.sum_nonneg fun _ _ => sq_nonneg _
  intro s
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hk s) (by positivity : 0 ≤ 8 / γ))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro l _
  rw [angularSum, ← mul_assoc, Finset.mul_sum]
  exact Finset.sum_le_sum fun p hp' => r.entry_bound ht hg hg' p hp' l

theorem FieldRows.output {K₀ : Lattice d → ℂ} (r : FieldRows v K₀)
    (ht : 0 < t) (hg : 0 < γ) (hg' : γ < 1 / 4)
    (hw : Orthonormal ℂ (fun j => (v j).w)) (hk : WeightedSum R t E K₀ M) :
    (∑ j, (v j).state.output) ≤ 8 / γ * M := by
  have hf (j) : (v j).state.output = ∑ p ∈ E, ‖⟪(v j).w, r.row p⟫_ℂ‖ ^ 2 := by
    change ‖(v j).shell‖ ^ 2 / _ = _
    rw [(v j).shell_sum, Finset.sum_div]
    exact Finset.sum_congr rfl (r.reproduce j)
  simp_rw [hf]
  rw [Finset.sum_comm]
  exact (Finset.sum_le_sum fun p _ => hw.sum_inner_products_le (r.row p)).trans
    (r.trace ht hg hg' hk)

/-- Spatial rows of the two approximation errors. The measure is the
repeated potential times Lebesgue measure. Its mass is copies times ∫ W.
The pointwise row identity removes the unimodular center phases. -/
structure ErrorRows (v : Fin J → Vector R γ t E) (B : Band) (K : ℕ) (H b I : ℝ) where
  ν : Measure (X d)
  finite : IsFiniteMeasure ν
  total : ν.real univ = I
  first : X d → Coeff d
  second : X d → Coeff d
  int : ∀ j, Integrable (fun x => ‖⟪(v j).w, first x⟫_ℂ‖ ^ 2 +
    ‖⟪(v j).w, second x⟫_ℂ‖ ^ 2) ν
  energy : ∀ j, (v j).state.error = ∫ x, (‖⟪(v j).w, first x⟫_ℂ‖ ^ 2 +
    ‖⟪(v j).w, second x⟫_ℂ‖ ^ 2) ∂ν
  localPhase : ∀ᵐ x ∂ν, ∃ a : Fin B.size → ℝ, (∀ i, 3 * |a i| ≤ H * b) ∧
    ‖first x‖ ^ 2 + ‖second x‖ ^ 2 =
      ∑ i, B.weight i * waveError K (B.radius i) (a i)

theorem ErrorRows.bessel {B : Band} (r : ErrorRows v B K H b I)
    (hw : Orthonormal ℂ (fun j => (v j).w)) :
    BesselErrors B H b K I (fun j => (v j).state) := by
  have := r.finite
  intro W hW
  let g := fun (j : Fin J) (x : X d) =>
    ‖⟪(v j).w, r.first x⟫_ℂ‖ ^ 2 + ‖⟪(v j).w, r.second x⟫_ℂ‖ ^ 2
  have hi (j : Fin J) : Integrable (g j) r.ν := r.int j
  have hh (j) : (v j).state.error = ∫ x, g j x ∂r.ν := r.energy j
  simp_rw [hh]
  have hconst (c : ℝ) : (∫ _ : X d, c ∂r.ν) = I * c := by
    rw [integral_const, smul_eq_mul, r.total]
  rw [← integral_finsetSum _ (fun j _ => hi j), ← hconst]
  refine integral_mono_ae (integrable_finsetSum _ fun j _ => hi j) (integrable_const _) ?_
  filter_upwards [r.localPhase] with x hx
  obtain ⟨a, ha, hE⟩ := hx
  change (∑ j, g j x) ≤ _
  unfold g
  rw [Finset.sum_add_distrib]
  refine le_trans (add_le_add (hw.sum_inner_products_le (r.first x))
    (hw.sum_inner_products_le (r.second x))) ?_
  rw [hE]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (hW i _ (ha i)) (B.weight_nonneg i)

end Packing.Filler
