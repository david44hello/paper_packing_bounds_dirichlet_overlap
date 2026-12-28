-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Repeated Fourier trials for the cube estimate in section 3.
module
public import Packing.Core
public import Packing.RepeatedTrials.Window

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ComplexConjugate InnerProductSpace
namespace Packing.RepeatedTrials
open Classical Stability
variable {d n k r : ℕ} {R b A δ M : ℝ}

variable {z₀ : ℝ} {C : Lattice d → Lattice d → ℂ}
  {f : X d → ℝ} {κ : Cutoffs}

/-- The low frequencies are outputs. All the retained frequencies are inputs. -/
def low (R : ℝ) (I : Finset (Lattice d)) := I.filter (fun p => ‖wave R p‖ ≤ 2)

def action (I : Finset (Lattice d)) (C : Lattice d → Lattice d → ℂ)
    (a : Modes d) (p : Lattice d) : ℂ := ∑ q ∈ I, C p q * a q

def pairing (I : Finset (Lattice d)) (R : ℝ)
    (C : Lattice d → Lattice d → ℂ) (a : Modes d) :=
  (∑ p ∈ low R I, conj (a p) * action I C a p).re

def kernelRow (I : Finset (Lattice d)) (R b : ℝ)
    (C : Lattice d → Lattice d → ℂ) (p : Lattice d) : Output I.card :=
  WithLp.toLp 2 fun j => conj (C p (atIndex I j) /
    ((root R b p : ℂ) * (root R b (atIndex I j) : ℂ)))

theorem kernelRow_sq (hb : b ∈ Ioo (0 : ℝ) (1/8)) {I : Finset (Lattice d)}
    (hi : ∀ p ∈ I, b ≤ deviation (wave R p))
    {p : Lattice d} (hp : p ∈ I) (j : Fin I.card) (E : Lattice d → ℝ)
    (hc : ∀ p q, ‖C p q‖^2 ≤ E (p-q) * ‖wave R (p-q)‖^2) :
    ‖kernelRow I R b C p j‖^2 ≤ E (p-atIndex I j) * pairWeight R b p (atIndex I j) := by
  let q := atIndex I j
  have hq := atIndex_mem I j
  change ‖conj (C p q / ((root R b p : ℂ) * (root R b q : ℂ)))‖ ^ 2 ≤
    E (p-q) * (‖wave R (p-q)‖ ^ 2 / (m R b p * m R b q))
  rw [RCLike.norm_conj, norm_div, div_pow, norm_mul, mul_pow, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, root_sq hb (hi p hp),
    root_sq hb (hi q hq), ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (hc p q) (mul_nonneg
    ((floor_pos hb).le.trans (m_floor hb (hi p hp)))
    ((floor_pos hb).le.trans (m_floor hb (hi q hq))))

theorem row_eval (hb : b ∈ Ioo (0 : ℝ) (1/8)) {I : Finset (Lattice d)}
    (hi : ∀ p ∈ I, b ≤ deviation (wave R p))
    (C : Lattice d → Lattice d → ℂ) {p : Lattice d} (hp : p ∈ I) (a : Modes d) :
    (root R b p : ℂ) * ⟪kernelRow I R b C p, coords I R b a⟫_ℂ = action I C a p := by
  rw [PiLp.inner_apply, Finset.mul_sum, action, ← sum_index]
  refine Finset.sum_congr rfl fun i _ => ?_
  let q := atIndex I i
  have hp' := Complex.ofReal_ne_zero.mpr (root_pos hb (hi p hp)).ne'
  have hq' := Complex.ofReal_ne_zero.mpr (root_pos hb (hi q (atIndex_mem _ _))).ne'
  rw [RCLike.inner_apply']
  change (root R b p : ℂ) * (conj (conj (C p q /
    ((root R b p : ℂ) * (root R b q : ℂ)))) * ((root R b q : ℂ) * a q)) = C p q * a q
  rw [starRingEnd_self_apply]
  field_simp

/-- Realize the weighted low row pairing by the actual rectangular operator.
The right singular directions therefore live in the original trial space. -/
theorem realize_rows (hb : b ∈ Ioo (0 : ℝ) (1/8))
    (T : Output n →ₗ[ℂ] Modes d) (hs : ∀ x, retained R b (T x))
    (hn : ∀ x, weightForm R b (T x) = ‖x‖^2)
    (E : Lattice d → ℝ) (he : ∀ p, 0 ≤ E p)
    (hE : ∀ I : Finset (Lattice d), ∑ p ∈ I, E p ≤ A * z₀)
    (hc : ∀ p q, ‖C p q‖^2 ≤ E (p-q) * ‖wave R (p-q)‖^2)
    (hw : ∀ I : Finset (Lattice d), (∀ x, (T x).support ⊆ I) →
      (∀ p ∈ I, b ≤ deviation (wave R p)) → ∀ x,
      perturbation κ R f (T x) ≤ A * ‖x‖^2 + pairing I R C (T x)) :
    ∃ k : ℕ, ∃ J : Output n →ₗ[ℂ] Output k,
      (∀ x, perturbation κ R f (T x) ≤ A * ‖x‖^2 + ‖x‖ * ‖J x‖) ∧
      ∃ r : ℕ, Nonempty (Rows J d R b A z₀ r) := by
  obtain ⟨I,hI,hi⟩ := Stability.Fourier.select
    (V := LinearMap.range T) (R := R) (b := b) inferInstance (by rintro _ ⟨x,rfl⟩; exact hs x)
  have hsub (x) := hI (T x) ⟨x,rfl⟩
  let W := low R I
  have hi' (i : Fin W.card) : atIndex W i ∈ I ∧ ‖wave R (atIndex W i)‖ ≤ 2 :=
    Finset.mem_filter.mp (atIndex_mem W i)
  let input : Output n →ₗᵢ[ℂ] Output I.card :=
    { (coords I R b).comp T with
      norm_map' := fun x => by
        change ‖coords I R b (T x)‖ = ‖x‖
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
          rw [coords_sq hb hi, sum_weight (hsub x), hn]) }
  let row := fun i => kernelRow I R b C (atIndex W i)
  let J : Output n →ₗ[ℂ] Output W.card :=
    { toFun := fun x => WithLp.toLp 2 (fun i => ⟪row i, input x⟫_ℂ)
      map_add' := by intros; ext; simp [inner_add_right]
      map_smul' := by intros; ext; simp [inner_smul_right] }
  refine ⟨W.card, J, ?_, I.card, ⟨{
    p := atIndex W
    s := atIndex I
    inj_p := atIndex_inj W
    inj_s := atIndex_inj I
    out_modes := fun i => ⟨(hi' i).2, hi _ (hi' i).1⟩
    in_modes := fun j => hi _ (atIndex_mem _ j)
    input := input
    row := row
    apply_eq := fun _ _ => rfl
    E := E
    positive := he
    parseval := hE
    multiplier := fun i j => kernelRow_sq hb hi (hi' i).1 j E hc }⟩⟩
  intro x
  have hle : ‖coords W R b (T x)‖ ≤ ‖x‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [coords_sq (I := W) hb (fun p hp => hi p (Finset.mem_filter.mp hp).1), ← hn,
      ← sum_weight (hsub x)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun p hp _ => mul_nonneg ((floor_pos hb).le.trans (m_floor hb (hi p hp))) (sq_nonneg _))
  have hpair : pairing I R C (T x) = (⟪coords W R b (T x), J x⟫_ℂ).re := by
    unfold pairing
    rw [PiLp.inner_apply, ← sum_index]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [RCLike.inner_apply']
    let p := atIndex W i
    change conj (T x p) * action I C (T x) p = conj ((root R b p : ℂ) * T x p) *
      ⟪kernelRow I R b C p, coords I R b (T x)⟫_ℂ
    rw [← row_eval hb hi C (hi' i).1, map_mul, Complex.conj_ofReal]
    ring
  refine (hw I hsub hi x).trans (add_le_add le_rfl ?_)
  rw [hpair]
  exact (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right hle (norm_nonneg _)))

end Packing.RepeatedTrials
