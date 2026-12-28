-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Packing.Core

@[expose] public noncomputable section
namespace Packing.PhaseCosts
open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
variable {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev Mat (ι : Type) := Matrix ι ι ℂ

def tr (A : Mat ι) : ℝ := A.trace.re
def quad (A : Mat ι) (v : ι → ℂ) : ℝ := (star v ⬝ᵥ A *ᵥ v).re

omit [DecidableEq ι] in
theorem quad_mono {A B : Mat ι} (h : A ≤ B) (v : ι → ℂ) : quad A v ≤ quad B v := by
  have hp := (Complex.nonneg_iff.mp ((Matrix.le_iff.mp h).dotProduct_mulVec_nonneg v)).1
  rw [Matrix.sub_mulVec,dotProduct_sub,Complex.sub_re] at hp
  exact sub_nonneg.mp hp

theorem tr_mul_mono {A B U : Mat ι} (h : A ≤ B) (hu : U.PosSemidef) :
    tr (A * U) ≤ tr (B * U) := by
  obtain ⟨Y,rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hu.nonneg
  have hp := ((Matrix.le_iff.mp h).mul_mul_conjTranspose_same Y).trace_nonneg
  rw [trace_mul_cycle,← Matrix.star_eq_conjTranspose] at hp
  have hh := (Complex.nonneg_iff.mp hp).1
  unfold tr
  rw [mul_sub,trace_sub,Complex.sub_re,trace_mul_comm _ B,trace_mul_comm _ A] at hh
  exact sub_nonneg.mp hh

/-- A positive source in the Lyapunov equation implies a positive solution.
Testing on eigenvectors avoids an improper matrix integral. -/
theorem lyapunov {D A : Mat ι} (hd : D.PosDef) (ha : A.IsHermitian)
    (h : 0 ≤ D * A + A * D) : 0 ≤ A := by
  apply Matrix.nonneg_iff_posSemidef.mpr
  apply ha.posSemidef_iff_eigenvalues_nonneg.mpr
  intro i
  let v := (ha.eigenvectorBasis i).ofLp
  have hv : v ≠ 0 := by
    intro hz
    apply ha.eigenvectorBasis.orthonormal.ne_zero i
    ext j
    exact congrFun hz j
  have hv' : A *ᵥ v = ha.eigenvalues i • v := ha.mulVec_eigenvectorBasis i
  have hp := (Complex.pos_iff.mp (hd.dotProduct_mulVec_pos hv)).1
  have hq := (Complex.nonneg_iff.mp (h.posSemidef.dotProduct_mulVec_nonneg v)).1
  have he : star v ᵥ* A = star (A *ᵥ v) := by rw [Matrix.star_mulVec,ha.eq]
  rw [add_mulVec,dotProduct_add,← mulVec_mulVec,← mulVec_mulVec,
    dotProduct_mulVec _ A,he,hv',mulVec_smul,dotProduct_smul,
    star_smul,star_trivial (ha.eigenvalues i),smul_dotProduct] at hq
  simp only [Complex.add_re,Complex.real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero] at hq
  change 0 ≤ _
  nlinarith

def diagR (b : ι → ℝ) : Mat ι := diagonal fun i => (b i : ℂ)
def syl (b : ι → ℝ) (W : Mat ι) : Mat ι :=
  Matrix.of fun i j => W i j / ((b i + b j : ℝ) : ℂ)

def metric (b : ι → ℝ) (l : ℝ) (W : Mat ι) : Mat ι := diagR b - l • syl b W

variable {b : ι → ℝ} {l : ℝ} {W V H : Mat ι}

omit [Fintype ι] in
theorem diag_pd (hb : ∀ i, 0 < b i) : (diagR b).PosDef :=
  Matrix.PosDef.diagonal fun i => Complex.pos_iff.mpr ⟨hb i,rfl⟩

theorem lyap_eq (hb : ∀ i, 0 < b i) (W : Mat ι) :
    diagR b * syl b W + syl b W * diagR b = W := by
  ext i j
  simp only [diagR,Matrix.add_apply,Matrix.diagonal_mul,Matrix.mul_diagonal,syl,Matrix.of_apply,Complex.ofReal_add]
  have h : (b i : ℂ) + b j ≠ 0 := by
    rw [← Complex.ofReal_add]
    exact Complex.ofReal_ne_zero.mpr (add_pos (hb i) (hb j)).ne'
  field_simp

omit [Fintype ι] [DecidableEq ι] in
theorem syl_herm (b : ι → ℝ) (h : W.IsHermitian) : (syl b W).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  simp only [syl,Matrix.of_apply,star_div₀,Complex.star_def,Complex.conj_ofReal]
  rw [show (starRingEnd ℂ) (W j i) = W i j from h.apply i j,add_comm (b j)]

theorem syl_mono (hb : ∀ i, 0 < b i) (h : W ≤ V) : syl b W ≤ syl b V := by
  have he : syl b V - syl b W = syl b (V-W) := by
    ext i j
    simp only [syl,Matrix.of_apply,Matrix.sub_apply,sub_div]
  rw [← sub_nonneg,he]
  apply lyapunov (diag_pd hb) (syl_herm b (Matrix.le_iff.mp h).isHermitian)
  rw [lyap_eq hb]
  exact sub_nonneg.mpr h

/-- A local source bounded by twice the free square costs at most D.
This applies to W ≤ P² on the changing disk. -/
theorem syl_le (hb : ∀ i, 0 < b i) (hw : W.PosSemidef)
    (h : W ≤ diagR b * diagR b + diagR b * diagR b) : syl b W ≤ diagR b := by
  rw [← sub_nonneg]
  apply lyapunov (diag_pd hb) ((diag_pd hb).isHermitian.sub (syl_herm b hw.isHermitian))
  rw [mul_sub,sub_mul,sub_add_sub_comm,lyap_eq hb]
  exact sub_nonneg.mpr h

theorem half_le (hb : ∀ i, 0 < b i) (hl : l ∈ Set.Ioo (0:ℝ) (1/8))
    (hw : W.PosSemidef) (h : W ≤ diagR b * diagR b + diagR b * diagR b) :
    diagR (fun i => b i/2) ≤ metric b l W := by
  have ha := ((Matrix.le_iff.mp (syl_le hb hw h)).smul hl.1.le).nonneg
  have hc := ((diag_pd hb).posSemidef.smul (show 0 ≤ 1/2-l by linarith [hl.2])).nonneg
  have he : diagR (fun i => b i/2) = (1/2:ℝ) • diagR b := by
    ext i j
    by_cases h' : i = j
    · subst j
      simp [diagR,Complex.real_smul]
      ring
    · simp [diagR,h']
  rw [he,metric,← sub_nonneg]
  refine (add_nonneg ha hc).trans_eq ?_
  rw [smul_sub,sub_smul]
  module

theorem metric_pd (hb : ∀ i, 0 < b i) (hl : l ∈ Set.Ioo (0:ℝ) (1/8))
    (hw : W.PosSemidef) (h : W ≤ diagR b * diagR b + diagR b * diagR b) :
    (metric b l W).PosDef := by
  have h0 := diag_pd (b := fun i => b i/2) fun i => half_pos (hb i)
  simpa only [add_sub_cancel] using
    h0.add_posSemidef (Matrix.le_iff.mp (half_le hb hl hw h))

theorem metric_square (hb : ∀ i, 0 < b i) (l : ℝ) (hw : W.PosSemidef) :
    diagR b * diagR b - l • W ≤ metric b l W * metric b l W := by
  have hp := posSemidef_conjTranspose_mul_self (l • syl b W)
  rw [conjTranspose_smul,star_trivial,(syl_herm b hw.isHermitian).eq] at hp
  refine (le_add_of_nonneg_right hp.nonneg).trans_eq ?_
  have he : l • W = diagR b * (l • syl b W) + (l • syl b W) * diagR b := by
    rw [mul_smul_comm,smul_mul_assoc,← smul_add,lyap_eq hb]
  rw [he,metric,sub_mul,mul_sub,mul_sub]
  abel

end Packing.PhaseCosts
