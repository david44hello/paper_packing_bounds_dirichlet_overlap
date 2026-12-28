-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Packing.Core
public import Packing.PhaseCosts.Windows

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
namespace Packing.PhaseCosts
open Classical Stability GramFactor Stability.Fourier Stability.Diagonal
variable {d : ℕ} {R τ M l : ℝ} {κ : Cutoffs} {f U : X d → ℝ}

open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {S : Finset (Stability.Lattice d)} {p : S → ℝ}

def synth (R : ℝ) (p : S → ℝ) (v : S → ℂ) (y : X d) :=
  ∑ i : S, ((p i : ℂ) * v i) * character R i.val y

def extend (p : S → ℝ) (v : S → ℂ) (j : Stability.Lattice d) : ℂ :=
  if hj : j ∈ S then (p ⟨j,hj⟩ : ℂ) * v ⟨j,hj⟩ else 0

theorem synth_eq (R : ℝ) (p : S → ℝ) (v : S → ℂ) (y : X d) :
    poly R (fun _ => 1) (embed S (extend p v)) y = synth R p v y := by
  rw [GramFactor.poly_embed,← Finset.sum_attach]
  simp [synth,extend,Finset.univ_eq_attach]

theorem synth_energy (hr : 0 < R) (p : S → ℝ) (v : S → ℂ) :
    Stability.average R (fun y => ‖synth R p v y‖^2) = ∑ i, p i^2 * ‖v i‖^2 := by
  simp_rw [← synth_eq]
  rw [GramFactor.parseval S hr,← Finset.sum_attach]
  simp [extend,Finset.univ_eq_attach,Real.norm_eq_abs,mul_pow,sq_abs]

structure Compression (R : ℝ) (p : S → ℝ) (f : X d → ℝ) where
  A : Mat S
  ps : A.PosSemidef
  eval : ∀ v : S → ℂ, quad A v = Stability.average R (fun y => f y * ‖synth R p v y‖^2)

theorem compress (hr : 0 < R) (p : S → ℝ) (hf : Potential (cube d R) f M) :
    Nonempty (Compression R p f) := by
  obtain ⟨n,Z,hZ⟩ := weighted_coordinates S hr zero_le_one hf (fun _ => 1)
  let Y : Matrix (Fin n) S ℂ := Matrix.of fun j i => (p i : ℂ) * Z i.val j
  refine ⟨⟨Yᴴ * Y,Matrix.posSemidef_conjTranspose_mul_self Y,?_⟩⟩
  intro v
  have he : Y *ᵥ v = WithLp.ofLp (push S Z (extend p v)) := by
    ext j
    rw [GramFactor.push_apply,← Finset.sum_attach S]
    simp [Matrix.mulVec,dotProduct,Y,extend,Finset.univ_eq_attach]
    apply Finset.sum_congr rfl
    intros
    ring
  have hz := hZ (extend p v)
  simp_rw [one_mul,synth_eq] at hz
  rw [← hz,quad,← Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,← Matrix.star_mulVec,he]
  let u := push S Z (extend p v)
  have heq : star u.ofLp ⬝ᵥ u.ofLp = inner ℂ u u := by
    rw [PiLp.inner_apply,dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.star_apply,RCLike.inner_apply,mul_comm]
    rfl
  change (star u.ofLp ⬝ᵥ u.ofLp).re = ‖u‖^2
  rw [heq,inner_self_eq_norm_sq_to_K]
  change ((‖u‖:ℂ)^2).re = _
  rw [← Complex.ofReal_pow,Complex.ofReal_re]

theorem Compression.diag (C : Compression R p f) (i : S) :
    (C.A i i).re = p i ^ 2 * Stability.average R f := by
  have hz (y : X d) : ‖synth R p (Pi.single i 1) y‖^2 = p i ^ 2 := by
    rw [synth,Finset.sum_eq_single i]
    · simp [Real.norm_eq_abs,sq_abs]
    · intro j _ h
      simp [Pi.single_eq_of_ne h]
    · simp
  have h := C.eval (Pi.single i 1)
  have he : star (Pi.single i (1:ℂ) : S → ℂ) = Pi.single i (1:ℂ) := by
    ext j
    by_cases hj : j = i <;> simp [hj]
  simp_rw [hz] at h
  rw [quad,he,single_dotProduct,Matrix.mulVec_single_one,one_mul] at h
  refine h.trans ?_
  rw [Stability.average,Stability.average,integral_mul_const]
  ring

theorem le_quad {ι : Type} [Fintype ι] {A B : Mat ι} (ha : A.IsHermitian)
    (hb : B.IsHermitian) (h : ∀ v, quad A v ≤ quad B v) : A ≤ B := by
  rw [Matrix.le_iff,Matrix.posSemidef_iff_dotProduct_mulVec_of_complex]
  intro x
  refine Complex.nonneg_iff.mpr ⟨?_,?_⟩
  · rw [Matrix.sub_mulVec,dotProduct_sub,Complex.sub_re]
    exact sub_nonneg.mpr (h x)
  · exact ((Matrix.isHermitian_iff_im_dotProduct_mulVec_eq_zero_of_complex.mp
      (hb.sub ha)) x).symm

theorem quad_diag {ι : Type} [Fintype ι] [DecidableEq ι] (b : ι → ℝ) (v : ι → ℂ) :
    quad (diagR b * diagR b) v = ∑ i, b i^2 * ‖v i‖^2 := by
  rw [quad,← Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,
    show star v ᵥ* diagR b = star (diagR b *ᵥ v) from by
      rw [Matrix.star_mulVec]
      have h : (diagR b)ᴴ = diagR b := by
        ext i j
        by_cases h' : i = j <;> simp [diagR,h',Ne.symm]
      rw [h]]
  rw [dotProduct,Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [diagR,Matrix.mulVec_diagonal,← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  ring

theorem synth_int (hf : Potential (cube d R) f M) (p : S → ℝ) (v : S → ℂ) :
    Integrable (fun y => f y * ‖synth R p v y‖^2) (cell d R) := by
  have hc : Continuous (fun y => ‖synth R p v y‖^2) := by
    unfold synth
    fun_prop
  refine ((integrable_cell hc (R := R)).const_mul M).mono'
    (hf.1.mul hc.aestronglyMeasurable) ?_
  filter_upwards [hf.2] with y h
  change ‖f y * ‖synth R p v y‖^2‖ ≤ M * ‖synth R p v y‖^2
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg h.1 (sq_nonneg _))]
  exact mul_le_mul_of_nonneg_right h.2 (sq_nonneg _)

theorem Compression.wle (D : Disk d R τ) (hr : 0 < R) (ht : 0 < τ)
    (C : Compression R (D.p κ) f) (hf : Potential (cube d R) f 1) :
    C.A ≤ diagR D.b * diagR D.b + diagR D.b * diagR D.b := by
  have hd := (diag_pd (D.b_pos ht)).isHermitian
  have hs : (diagR D.b * diagR D.b).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [conjTranspose_mul,hd.eq]
  refine le_quad C.ps.isHermitian (hs.add hs) fun v => ?_
  have he (A B : Mat D.S) : quad (A+B) v = quad A v + quad B v := by
    rw [quad,Matrix.add_mulVec,dotProduct_add,Complex.add_re]
    rfl
  rw [C.eval,he,quad_diag]
  refine le_trans (b := Stability.average R (fun y => ‖synth R (D.p κ) v y‖^2)) ?_ ?_
  · exact div_le_div_of_nonneg_right (integral_mono_ae (synth_int hf _ _)
      (integrable_cell (by unfold synth; fun_prop))
      (hf.2.mono fun _ h => mul_le_of_le_one_left (sq_nonneg _) h.2)) (pow_nonneg hr.le _)
  rw [synth_energy hr,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← add_mul]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  by_cases hi : D.p κ i = 0
  · rw [hi]
    nlinarith
  have h : ‖wave R i.val‖^2 < (3/8:ℝ)^2 :=
    lt_of_not_ge (fun h => hi (κ.far _ h))
  have hp : D.p κ i ∈ Icc (0:ℝ) 1 := κ.rangeP _
  nlinarith [D.b_sq ht i,hp.1,hp.2]

theorem compression_sub {g a : X d → ℝ}
    (hr : 0 < R) (hf : Potential (cube d R) f 1)
    (hg : Potential (cube d R) g 1) (ha : Potential (cube d R) a 1)
    (C : Compression R p f) (B : Compression R p g) (H : Compression R p a)
    (h : ∀ᵐ y ∂cell d R, f y - g y ≤ a y) :
    C.A - B.A ≤ H.A := by
  refine le_quad (C.ps.isHermitian.sub B.ps.isHermitian) H.ps.isHermitian fun v => ?_
  have he : quad (C.A - B.A) v = quad C.A v - quad B.A v := by
    rw [quad,Matrix.sub_mulVec,dotProduct_sub,Complex.sub_re]
    rfl
  rw [he,C.eval,B.eval,H.eval,Stability.average,Stability.average,Stability.average,
    ← sub_div,← integral_sub (synth_int hf p v) (synth_int hg p v)]
  refine div_le_div_of_nonneg_right (integral_mono_ae ((synth_int hf p v).sub
    (synth_int hg p v)) (synth_int ha p v) ?_) (pow_nonneg hr.le _)
  filter_upwards [h] with y hy
  exact (sub_mul (f y) (g y) _).symm.le.trans (mul_le_mul_of_nonneg_right hy (sq_nonneg _))

end Packing.PhaseCosts
