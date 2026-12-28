-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Use the shared Dirichlet heat flow to obtain the base eigenbasis and its diagonal bound.
module
public import Packing.Core
public import Packing.Product.Lifting

@[expose] public noncomputable section
open MeasureTheory Set HeatDomain
open scoped RealInnerProductSpace ComplexConjugate
namespace Packing.Product
variable {n r : ℕ}

def peak (n : ℕ) := (4 * Real.pi * (2*1)) ^ (-(n : ℝ) / 2)
def heatConstant (n : ℕ) := Real.exp 4 * peak n

namespace Drum
variable (P : Drum n r)

theorem regular : RegularData P.base := ⟨P.hn,P.baseOpen,P.baseBound,P.baseNE⟩
def flow := HeatDomain.spectralFlow P.regular

theorem basis_mem (i : ℕ) :
    MemLp (fun x => ((P.flow.basis i x : ℝ) : ℂ)) 2 (volume.restrict P.base) := by
  refine (Lp.memLp (P.flow.basis i)).mono ?_ ?_
  · exact (Complex.continuous_ofReal.comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable (P.flow.basis i)))
  · exact ae_of_all _ (fun x => by simp)

def phi (i : ℕ) : BaseL2 P := (P.basis_mem i).toLp _

theorem phi_ae (i : ℕ) : ∀ᵐ x ∂volume.restrict P.base,
    P.phi i x = ((P.flow.basis i x : ℝ) : ℂ) := (P.basis_mem i).coeFn_toLp

theorem phi_orth : Orthonormal ℂ P.phi := by
  classical
  rw [orthonormal_iff_ite]
  intro i j
  have h := (orthonormal_iff_ite.mp P.flow.basis.orthonormal) i j
  have he : inner ℂ (P.phi i) (P.phi j) =
      ((inner ℝ (P.flow.basis i) (P.flow.basis j) : ℝ) : ℂ) := by
    rw [L2.inner_def, L2.inner_def, ← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards [P.phi_ae i, P.phi_ae j] with x hi hj
    simp [hi,hj]
  rw [he,h]
  split <;> simp

theorem response (i : ℕ) :
    ∀ᵐ x ∂volume.restrict P.base, Real.exp (-P.eig i) * P.flow.basis i x =
      ∫ y in P.base, kernel P.base 1 x y * P.flow.basis i y := by
  have h := P.flow.represents one_pos (P.flow.basis i)
  rw [P.flow.heat_modes 1 zero_le_one, mul_one] at h
  exact (Lp.coeFn_smul (Real.exp (-P.eig i)) (P.flow.basis i)).symm.trans h

theorem phi_band (E : ℝ) (I : Finset ℕ) (hi : ∀ i ∈ I, P.eig i ≤ E) :
    ∀ᵐ x ∂volume.restrict P.base,
      ∑ i ∈ I, ‖P.phi i x‖^2 ≤ Real.exp (2*E) * peak n := by
  filter_upwards [ae_restrict_mem P.baseOpen.measurableSet, ae_all_iff.mpr P.response,
    ae_all_iff.mpr P.phi_ae] with x hx hresp he
  let v := (kernel_memLp P.regular hx one_pos).toLp _
  have hv : ‖v‖^2 ≤ peak n :=
    (row_norm_sq P.regular hx one_pos).trans_le
      (kernel_le_peak P.base (mul_pos two_pos one_pos) x x)
  have hs := (P.flow.basis.orthonormal.sum_inner_products_le (s := I) v).trans hv
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hs (Real.exp_pos _).le)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hI
  have hh : ⟪P.flow.basis i, v⟫ = Real.exp (-P.eig i) * P.flow.basis i x := by
    rw [real_inner_comm]
    exact (row_inner P.regular hx one_pos _).trans (hresp i).symm
  rw [he, Complex.norm_real, hh, norm_mul, mul_pow, ← mul_assoc,
    Real.norm_of_nonneg (Real.exp_pos _).le, sq (Real.exp (-P.eig i)),
    ← Real.exp_add, ← Real.exp_add]
  exact le_mul_of_one_le_left (sq_nonneg _) (Real.one_le_exp_iff.mpr (by linarith [hi i hI]))

def baseSystem {C : ℝ} (hc : heatConstant n ≤ C) : BaseSystem P C where
  phi := P.phi
  orth := P.phi_orth
  bounded := by
    intro i
    refine ⟨Real.sqrt (Real.exp (2 * P.eig i) * peak n), ?_⟩
    filter_upwards [P.phi_band (P.eig i) {i} (by simp)] with x hx
    exact Real.le_sqrt_of_sq_le (by simpa using hx)
  diag I hi := by
    filter_upwards [P.phi_band 2 I hi] with x hx
    refine hx.trans ?_
    norm_num
    exact hc

end Drum
end Packing.Product
