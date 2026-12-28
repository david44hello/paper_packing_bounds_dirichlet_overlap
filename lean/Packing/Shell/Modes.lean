-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - The Fourier shell estimates for nested domains in Section 2.
module
public import Packing.Shell.Normalization
public import Packing.Shell.Kernel
public import Packing.Shell.Transform

@[expose] public noncomputable section
open MeasureTheory Set Module
open scoped InnerProductSpace
namespace Packing.Shell
variable {d : ℕ} {t : ℝ}

open HeatDomain
open scoped ENNReal

variable {F S : Set (X d)}

/-- Riesz mean, including exactly the counted modes. The zero terms at
ties cost nothing and no eigenvalue of the empty domain is needed. -/
theorem riesz_counted (hd : 2 ≤ d) (hs : IsOpen S) (hb : Bornology.IsBounded S) (a : ℝ) :
    rieszMean 1 S a = ∑ i : Fin (count S a), (a - eigenvalue S i) := by
  classical
  rcases S.eq_empty_or_nonempty with h|hn
  · have hc : count S a = 0 := by simp [count,h]
    rw [hc, Finset.univ_eq_empty, Finset.sum_empty]
    simp [h, rieszMean]
  have hv : volume S ≠ ⊤ := hb.measure_lt_top.ne
  have hx := ((eigenvalue_atTop (by omega) hs hn hv).eventually_gt_atTop a).exists
  let k := Nat.find hx
  have he : {i | eigenvalue S i ≤ a} = Iio k := by
    ext i
    change eigenvalue S i ≤ a ↔ i < k
    exact ⟨fun h => lt_of_not_ge fun hi => (not_lt.mpr h)
      ((show a < eigenvalue S k from Nat.find_spec hx).trans_le
        (eigenvalue_monotone (by omega) hs hn hi)),
      fun h => le_of_not_gt (Nat.find_min hx h)⟩
  have hc : count S a = k := by simp [count, hn.ne_empty, he]
  have hi (i : ℕ) : eigenvalue S i ≤ a ↔ i < k := Set.ext_iff.mp he i
  rw [hc, rieszMean, ite_eq_right hn.ne_empty, tsum_eq_sum (s := Finset.range k)]
  · rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun i _ => by
      rw [Real.rpow_one, max_eq_left (sub_nonneg.mpr ((hi _).mpr i.isLt))]
  intro i h
  rw [Real.rpow_one, max_eq_right (sub_nonpos.mpr (le_of_not_ge (mt (hi i).mp
    (mt Finset.mem_range.mpr h))))]

/-- Two trial families in L²(S). The first satisfies a kinetic energy
bound. The second is orthonormal with the prescribed individual energies. -/
structure Modes (F S : Set (X d)) (t : ℝ) where
  first : Trial (count F 1) →ₗᵢ[ℂ] Hspace S
  second : Fin (count S (1-t)) → Hspace S
  orth : Orthonormal ℂ second
  kinetic : ∀ v, Integrable (fun q => ‖q‖^2 * power (transform S (first v)) q)
  rayleigh : ∀ v, (∫ q, ‖q‖^2 * power (transform S (first v)) q) ≤ ‖v‖^2
  kinetic2 : ∀ i, Integrable (fun q => ‖q‖^2 * power (transform S (second i)) q)
  energy2 : ∀ i, (∫ q, ‖q‖^2 * power (transform S (second i)) q) = eigenvalue S i

namespace Modes
variable (M : Modes F S t)

def constraints : Trial (count F 1) →ₗ[ℂ] (Fin (count S (1-t)) → ℂ) :=
  LinearMap.pi fun i => (innerₛₗ ℂ (M.second i)).comp M.first.toLinearMap

abbrev space := LinearMap.ker M.constraints

abbrev k := finrank ℂ M.space

def includeTrial : Trial M.k →ₗᵢ[ℂ] Trial (count F 1) :=
  M.space.subtypeₗᵢ.comp (stdOrthonormalBasis ℂ M.space).repr.symm.toLinearIsometry

theorem rank : N F 1 ≤ N S (1-t) + M.k := by
  have h := M.constraints.finrank_range_add_finrank_ker
  have hle := (LinearMap.range M.constraints).finrank_le
  simp [Trial] at h hle
  unfold N
  exact_mod_cast (show count F 1 ≤ count S (1-t) + M.k from
    h.symm.le.trans (Nat.add_le_add_right hle _))

theorem perpendicular (v : Trial M.k) (i : Fin (count S (1-t))) :
    ⟪M.second i, M.first (M.includeTrial v)⟫_ℂ = 0 := by
  have h : M.includeTrial v ∈ M.space :=
    ((stdOrthonormalBasis ℂ M.space).repr.symm v).property
  exact congrFun (LinearMap.mem_ker.mp h) i

theorem joint {m : ℕ} (v : Fin m → Trial M.k) (hv : Orthonormal ℂ v) :
    Orthonormal ℂ (Sum.elim M.second (M.first ∘ M.includeTrial ∘ v)) := by
  have h : Orthonormal ℂ (M.first ∘ M.includeTrial ∘ v) :=
    M.first.orthonormal_comp_iff.mpr (M.includeTrial.orthonormal_comp_iff.mpr hv)
  constructor
  · rintro (i|i)
    · exact M.orth.1 i
    exact h.1 i
  rintro (i|i) (j|j) hij
  · exact M.orth.2 (fun he => hij (congrArg Sum.inl he))
  · exact M.perpendicular _ _
  · exact inner_eq_zero_symm.mp (M.perpendicular _ _)
  exact h.2 (fun he => hij (congrArg Sum.inr he))

def density (q : X d) := ∑ i, power (transform S (M.second i)) q

theorem bessel (hb : Bornology.IsBounded S) {m : ℕ}
    (v : Fin m → Trial M.k) (hv : Orthonormal ℂ v) (q : X d) :
    M.density q + ∑ i, power (transform S (M.first (M.includeTrial (v i)))) q ≤
      (2*Real.pi)^(-(d:ℝ)) * vol S := by
  have h := (M.joint v hv).sum_inner_products_le (s := Finset.univ) (wave S q)
  rw [wave_norm hb, Fintype.sum_sum_type] at h
  simp_rw [norm_inner_symm _ (wave S q)] at h
  exact h


theorem density_integrable (hs : IsOpen S) (hb : Bornology.IsBounded S) : Integrable M.density :=
  integrable_finsetSum _ (fun i _ => (transform_power hs hb (M.second i)).1)

theorem density_kinetic : Integrable (fun q => ‖q‖^2 * M.density q) := by
  simp only [density, Finset.mul_sum]
  exact integrable_finsetSum _ (fun i _ => M.kinetic2 i)

theorem density_moment (hd : 2 ≤ d) (hs : IsOpen S) (hb : Bornology.IsBounded S) :
    (1-t) * (∫ q, M.density q) - (∫ q, ‖q‖^2 * M.density q) =
      rieszMean 1 S (1-t) := by
  simp only [density, Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => (transform_power hs hb (M.second i)).1), integral_finsetSum _ (fun i _ => M.kinetic2 i),
    Finset.mul_sum, ← Finset.sum_sub_distrib, riesz_counted hd hs hb]
  exact Finset.sum_congr rfl fun i _ => by
    rw [(transform_power hs hb (M.second i)).2, M.orth.norm_eq_one i, one_pow, M.energy2, mul_one]

/-- Impose the orthogonality constraints without selecting eigenvalues of
the leakage quadratic form. -/
def spectral (hd : 2 ≤ d) (hs : IsOpen S) (hb : Bornology.IsBounded S) :
    Spectral F S t where
  n := M.k
  rank := M.rank
  T := (transform S).comp (M.first.toLinearMap.comp M.includeTrial.toLinearMap)
  mass v := (transform_power hs hb (M.first (M.includeTrial v))).1
  kinetic v := M.kinetic _
  plancherel v := (transform_power hs hb (M.first (M.includeTrial v))).2.trans
    (by rw [M.first.norm_map, M.includeTrial.norm_map])
  rayleigh v := (M.rayleigh (M.includeTrial v)).trans_eq (by rw [M.includeTrial.norm_map])
  R := M.density
  pos q := Finset.sum_nonneg fun _ _ => sq_nonneg _
  removedMass := M.density_integrable hs hb
  removedEnergy := M.density_kinetic
  moment := M.density_moment hd hs hb
  bessel := M.bessel hb

def Identity (K : X d → ℂ) : Prop :=
  ∀ v p, Integrable (fun ξ => K ξ * transform S (M.first v) (p-ξ)) ∧
    transform S (M.first v) p = ∫ ξ, K ξ * transform S (M.first v) (p-ξ)

theorem reproduces (hd : 2 ≤ d) (hs : IsOpen S) (hb : Bornology.IsBounded S)
    {K : X d → ℂ} (h : M.Identity K) : Reproduces (M.spectral hd hs hb) K :=
  fun v p => h (M.includeTrial v) p

end Modes

end Packing.Shell
