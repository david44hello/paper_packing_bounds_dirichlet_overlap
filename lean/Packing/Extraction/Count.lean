-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Spectral projections and disjoint extraction in Section 7.
module
public import Packing.Core
public import Packing.Extraction.Projection

@[expose] public noncomputable section
open Bornology Filter MeasureTheory Set HeatDomain TauCeti TauCeti.Manifold
open PaperLib.RiemannianGeometry
open scoped InnerProductSpace RealInnerProductSpace Topology ENNReal Function
namespace Packing.Extraction
variable {d m : ℕ} {U V : Set (X d)} {s t k : ℝ}

open Metric

section Count
variable {ι κ Y Z H G : Type} [Fintype ι] [Fintype κ]
  [AddCommGroup Y] [Module ℝ Y] [AddCommGroup Z] [Module ℝ Z]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]

/-- Synthesis of a vector from arbitrary trial functions. -/
def synth (v : ι → Y) : EuclideanSpace ℝ ι →ₗ[ℝ] Y where
  toFun c := ∑ i, c i • v i
  map_add' c d := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' a c := by simp [Finset.smul_sum,smul_smul]

theorem synth_apply (v : ι → Y) (c : EuclideanSpace ℝ ι) : synth v c = ∑ i, c i • v i := rfl

theorem synth_orth (v : ι → H) (hv : Orthonormal ℝ v) (c : EuclideanSpace ℝ ι) :
    ‖synth v c‖^2 = ‖c‖^2 := by
  rw [← real_inner_self_eq_norm_sq,synth_apply,hv.inner_sum, EuclideanSpace.norm_sq_eq]
  simp [sq]

/-- Bessel's inequality for a finite Hilbert–Schmidt norm.
This proof expands the squared norm of the residual in H. -/
theorem synth_bessel (v : ι → H) (b : κ → EuclideanSpace ℝ ι)
    (hb : Orthonormal ℝ b) :
    ∑ j, ‖synth v (b j)‖^2 ≤ ∑ i, ‖v i‖^2 := by
  classical
  let w := fun j => synth v (b j)
  let p := fun i => ∑ j, b j i • w j
  have hip (j k : κ) :
      (∑ i, b j i * b k i) = if j = k then 1 else 0 := by
    have h := orthonormal_iff_ite.mp hb j k
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h
    simpa [dotProduct, mul_comm] using h
  have h1 : (∑ i, ⟪v i, p i⟫_ℝ) = ∑ j, ‖w j‖^2 := by
    simp only [p,inner_sum,real_inner_smul_right]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [← real_inner_self_eq_norm_sq]
    conv_rhs => lhs; unfold w; rw [synth_apply]
    rw [sum_inner]
    simp only [real_inner_smul_left]
  have h2 : (∑ i, ‖p i‖^2) = ∑ j, ‖w j‖^2 := by
    simp only [← real_inner_self_eq_norm_sq,p,sum_inner,inner_sum,
      real_inner_smul_left,real_inner_smul_right]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm, Finset.sum_eq_single j]
    · simp only [← mul_assoc,← Finset.sum_mul,hip,ite_true,one_mul]
    · intro k _ hkj
      simp only [← mul_assoc,← Finset.sum_mul,hip,ite_eq_right hkj.symm,zero_mul]
    · simp
  have hn := Finset.sum_nonneg (s := Finset.univ)
    (fun i _ => sq_nonneg ‖v i - p i‖)
  simp only [norm_sub_sq_real, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum,h1,h2] at hn
  change (∑ j, ‖w j‖^2) ≤ _
  linarith

theorem kernel_loss (T : EuclideanSpace ℝ ι →ₗ[ℝ] (κ → ℝ))
    (u : ι → H) (w : ι → G) (ht : 0 ≤ t) {ζ : ℝ} (hζ : 0 < ζ)
    (h : ∀ c, T c = 0 → ζ * ‖c‖^2 ≤ ‖synth u c‖^2 + t * ‖synth w c‖^2) :
    ζ * ((Fintype.card ι : ℝ) - Fintype.card κ) ≤
      ∑ i, (‖u i‖^2 + t * ‖w i‖^2) := by
  let K := LinearMap.ker T
  let b := stdOrthonormalBasis ℝ K
  let v := fun j => (b j : EuclideanSpace ℝ ι)
  have hv : Orthonormal ℝ v := ⟨b.orthonormal.1,b.orthonormal.2⟩
  have hr := T.range.finrank_le
  have hk : (Fintype.card ι : ℝ) - Fintype.card κ ≤ Module.finrank ℝ K := by
    have hdim := T.finrank_range_add_finrank_ker
    rw [Module.finrank_pi] at hr
    rw [finrank_euclideanSpace] at hdim
    apply sub_le_iff_le_add.mpr
    exact_mod_cast (show Fintype.card ι ≤ Module.finrank ℝ T.ker + Fintype.card κ by omega)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left hk hζ.le).trans ?_
  refine le_trans ?_ (add_le_add (synth_bessel u v hv)
    (mul_le_mul_of_nonneg_left (synth_bessel w v hv) ht))
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  have hh := Finset.sum_le_sum (s := Finset.univ) fun j _ => h (v j) (b j).property
  simpa [hv.1, mul_comm] using hh

/-- Cancellation in the shifted Rayleigh form. Only the part of z outside
the original band contributes a positive error. -/
theorem form_le (J : Y →ₗ[ℝ] H) (D : Y →ₗ[ℝ] G)
    (v : ι → Y) (hv : Orthonormal ℝ (fun i => J (v i)))
    (eig : ι → ℝ) (heig : ∀ i, 0 ≤ eig i ∧ t * eig i ≤ 1)
    (ht : 0 < t) (he : ∀ i y, ⟪D (v i), D y⟫_ℝ = eig i * ⟪J (v i), J y⟫_ℝ)
    (c : EuclideanSpace ℝ ι) (z : Y) :
    t * ‖D z‖^2 - ‖J z‖^2 ≤ t * ‖D (synth v c - z)‖^2 := by
  let x := synth v c
  have hJ (i : ι) : ⟪J (v i), J x⟫_ℝ = c i := by
    simp only [x,synth_apply,map_sum,map_smul]
    exact hv.inner_right_sum c.ofLp (Finset.mem_univ i)
  have hD (y : Y) : ⟪D x, D y⟫_ℝ =
      ∑ i, c i * (eig i * ⟪J (v i),J y⟫_ℝ) := by
    simp only [x,synth_apply,map_sum,map_smul,sum_inner,real_inner_smul_left,he]
  have hh : 2*t*⟪D x,D z⟫_ℝ - t*‖D x‖^2 ≤ ‖J z‖^2 := by
    rw [← real_inner_self_eq_norm_sq,hD,hD]
    refine le_trans ?_ (hv.sum_inner_products_le (s := Finset.univ) (J z))
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro i _
    simp only [Real.norm_eq_abs,sq_abs,hJ]
    have hl := mul_nonneg ht.le (heig i).1
    nlinarith [mul_nonneg hl (sq_nonneg (c i - ⟪J (v i),J z⟫_ℝ)),
      mul_nonneg (sub_nonneg.mpr (heig i).2) (sq_nonneg ⟪J (v i),J z⟫_ℝ)]
  change _ ≤ t * ‖D (x-z)‖^2
  rw [map_sub,norm_sub_sq_real]
  linarith


theorem trial_count (J : Y →ₗ[ℝ] H) (D : Y →ₗ[ℝ] G)
    (v : ι → Y) (hv : Orthonormal ℝ (fun i => J (v i)))
    (eig : ι → ℝ) (heig : ∀ i, 0 ≤ eig i ∧ t * eig i ≤ 1)
    (ht : 0 < t) (he : ∀ i y, ⟪D (v i), D y⟫_ℝ = eig i * ⟪J (v i), J y⟫_ℝ)
    (z : ι → Z) (E : Z →ₗ[ℝ] Y) (T : Z →ₗ[ℝ] (κ → ℝ))
    {ζ : ℝ} (hζ : 0 < ζ) (hζ' : ζ < 1/2)
    (hlow : ∀ y, T y = 0 → (1+ζ)^2 * ‖J (E y)‖^2 ≤ t * ‖D (E y)‖^2) :
    ζ * ((Fintype.card ι : ℝ) - Fintype.card κ) ≤
      ∑ i, (‖J (v i - E (z i))‖^2 + t * ‖D (v i - E (z i))‖^2) := by
  apply kernel_loss (T.comp (synth z)) _ _ ht.le hζ
  intro c hc
  let x := synth v c
  let y := E (synth z c)
  have h1 := hlow (synth z c) hc
  have h2 := form_le J D v hv eig heig ht he c y
  have h3 : 2*ζ * ‖J y‖^2 ≤ t * ‖D (x-y)‖^2 := by
    change (1+ζ)^2 * ‖J y‖^2 ≤ t * ‖D y‖^2 at h1
    change t * ‖D y‖^2 - ‖J y‖^2 ≤ t * ‖D (x-y)‖^2 at h2
    nlinarith [mul_nonneg (sq_nonneg ζ) (sq_nonneg ‖J y‖)]
  have h4 : ‖c‖^2 ≤ 2 * ‖J (x-y)‖^2 + 2 * ‖J y‖^2 := by
    have hn : ‖J x‖^2 = ‖c‖^2 := by
      rw [← synth_orth _ hv c]
      simp [x,synth_apply]
    have hle : ‖J x‖ ≤ ‖J (x-y)‖ + ‖J y‖ := by
      simpa only [← map_add, sub_add_cancel] using norm_add_le (J (x-y)) (J y)
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) hle 2,sq_nonneg (‖J (x-y)‖ - ‖J y‖)]
  have h5 : ζ * ‖c‖^2 ≤ ‖J (x-y)‖^2 + t * ‖D (x-y)‖^2 := by
    linarith [mul_le_mul_of_nonneg_left h4 hζ.le,
      mul_nonneg (show 0 ≤ 1-2*ζ by linarith) (sq_nonneg ‖J (x-y)‖)]
  simpa only [x,y,synth_apply,map_sub,map_sum,map_smul,smul_sub,Finset.sum_sub_distrib] using h5

end Count
end Packing.Extraction
