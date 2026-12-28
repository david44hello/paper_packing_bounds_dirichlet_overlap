-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Repeated Fourier trials for the cube estimate in section 3.
module
public import Packing.Core
public import Packing.RepeatedTrials.Energy

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ComplexConjugate InnerProductSpace
namespace Packing.RepeatedTrials
open Classical Stability
variable {d n k r : ℕ} {R b A δ M : ℝ}

variable {G : Set (X d)} {W : X d → ℝ} {η Z : ℝ}

theorem cs {ι : Type} (I : Finset ι) (a b : ι → ℂ) :
    ‖∑ i ∈ I, a i * b i‖^2 ≤ (∑ i ∈ I, ‖a i‖^2) * ∑ i ∈ I, ‖b i‖^2 := by
  have h := pow_le_pow_left₀ (norm_nonneg _)
    (norm_sum_le I (fun i => a i * b i)) 2
  simp only [norm_mul] at h
  exact h.trans (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)

theorem coeff_mass (hR : 0 < R) (hG : G ⊆ cube d R)
    (B : BasisTests G W η n) (x : Block n) :
    HasSum (fun p => ‖coeffMap R B.e x p‖^2) ((R^d)⁻¹ * sumSq x) := by
  rw [coeff_eq,← B.mass x]
  exact PeriodicField.hasSum_energy hR (testC_mem _ _) ((testC_sup _ _).trans hG)

def projMass (I : Finset (Lattice d)) (a : Lattice d → ℂ) := ∑ p ∈ I, ‖a p‖^2

/-- A common truncation controls the entire complex span. We first obtain the
bound between two finite windows and then pass to the limit in the larger one. -/
theorem common_mass (hR : 0 < R) (hG : G ⊆ cube d R)
    (B : BasisTests G W η n) {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ I : Finset (Lattice d) in atTop, ∀ x : Block n,
      (R^d)⁻¹ * sumSq x - projMass I (coeffMap R B.e x) ≤
      ρ * ((R^d)⁻¹ * sumSq x) := by
  let e := B.e
  let g := fun (p : Lattice d) (i : Fin n) => PeriodicField.average R (valC (e i)) p
  let Z := ∑ i, (R^d)⁻¹ * ∫ y, ‖valC (e i) y‖^2
  have hg : HasSum (fun p => ∑ i, ‖g p i‖^2) Z :=
    hasSum_sum (s := Finset.univ) (fun i _ =>
      PeriodicField.hasSum_energy hR (mem_val (e i)) ((sup_val _).trans hG))
  have ht : Tendsto (fun I : Finset (Lattice d) => ∑ p ∈ I, ∑ i, ‖g p i‖^2)
      atTop (𝓝 Z) := hg
  filter_upwards [ht.eventually (lt_mem_nhds (show Z - ρ * (R^d)⁻¹ < Z by
    exact sub_lt_self _ (by positivity)))] with I hi
  intro x
  have hc : Tendsto (fun J => projMass J (coeffMap R e x)) atTop
      (𝓝 ((R^d)⁻¹ * sumSq x)) := coeff_mass hR hG B x
  apply le_of_tendsto (hc.sub_const (projMass I (coeffMap R e x)))
  filter_upwards [eventually_ge_atTop I] with J hj
  have H : (∑ p ∈ J \ I, ∑ i, ‖g p i‖^2) ≤ ρ * (R^d)⁻¹ := by
    have he := Finset.sum_sdiff hj (f := fun p => ∑ i, ‖g p i‖^2)
    have hZ := sum_le_hasSum J (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _)) hg
    change Z - ρ * (R^d)⁻¹ < ∑ p ∈ I, ∑ i, ‖g p i‖^2 at hi
    linarith only [he,hZ,hi]
  change projMass J (coeffMap R e x) - projMass I (coeffMap R e x) ≤ _
  unfold projMass
  rw [← Finset.sum_sdiff_eq_sub hj]
  refine (Finset.sum_le_sum (fun p _ => cs Finset.univ x (g p))).trans ?_
  rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left H (sumSq_nonneg x)).trans_eq (by ring)

theorem low_finite (d : ℕ) (hR : 1 ≤ R) :
    ∃ J : Finset (Lattice d), ∀ p, ‖wave R p‖ ≤ 2 → p ∈ J := by
  let S := {p : Lattice d | ‖wave R p‖ ≤ 2}
  have h : S.Finite := by
    by_contra hi
    obtain ⟨k,hk⟩ := exists_nat_gt (((2:ℝ)+1)^d * R^d)
    obtain ⟨I,hI,hk'⟩ := Set.Infinite.exists_subset_card_eq hi k
    have hh := Radial.ball_card hR I 0 (show (0:ℝ) ≤ 2 by norm_num)
      (fun p hp => by rw [dist_zero_right]; exact hI hp)
    rw [hk'] at hh
    exact hk.not_ge hh
  exact ⟨h.toFinset,fun _ hp => h.mem_toFinset.mpr hp⟩

def residual (R : ℝ) (I : Finset (Lattice d)) (v : Field G R Z)
    (e : Fin n → HeatDomain.testFunctions G) (p : Lattice d) (i : Fin n) :=
  ∑ q ∈ I, (hat R v.f (p-q) - PeriodicField.divCoeff R v.H (p-q)) *
    PeriodicField.average R (valC (e i)) q

theorem residual_zero (hR : 0 < R) (ho : IsOpen G) (hG : G ⊆ cube d R)
    (v : Field G R Z) (e : Fin n → HeatDomain.testFunctions G) (p : Lattice d) (i : Fin n) :
    Tendsto (fun I => residual R I v e p i) atTop (𝓝 0) := by
  have h := (v.convolution hR ho hG (e i) p).mul_left ((R^d : ℝ) : ℂ)⁻¹
  rw [mul_zero] at h
  unfold residual
  change HasSum _ _
  exact h.congr_fun fun q => by unfold PeriodicField.average; ring

theorem common_residual (hR : 0 < R) (ho : IsOpen G) (hG : G ⊆ cube d R)
    (v : Field G R Z) (e : Fin n → HeatDomain.testFunctions G) (J : Finset (Lattice d))
    {t : ℝ} (ht : 0 < t) :
    ∀ᶠ I : Finset (Lattice d) in atTop, (∑ p ∈ J, ∑ i, ‖residual R I v e p i‖^2) ≤ t := by
  have h : Tendsto (fun I => ∑ p ∈ J, ∑ i, ‖residual R I v e p i‖^2) atTop
      (𝓝 (∑ _p ∈ J, ∑ _i : Fin n, ‖(0 : ℂ)‖^2)) :=
    tendsto_finsetSum _ fun p _ => tendsto_finsetSum _ fun i _ =>
      (residual_zero hR ho hG v e p i).norm.pow 2
  simp only [norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
    Finset.sum_const_zero] at h
  exact h.eventually (ge_mem_nhds ht)

end Packing.RepeatedTrials
