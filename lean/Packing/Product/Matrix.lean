-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - The product Fourier argument for the two direct estimates of Theorem 5.1.
module
public import Packing.Core
public import Packing.Product.Profile

@[expose] public noncomputable section
open MeasureTheory Set Filter
namespace Packing.Product
variable {n r m : ℕ}

local instance phaseMeasure : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance phaseProb : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)


abbrev Index (r : ℕ) := Lattice r × ℕ × ℕ
abbrev Entries (r : ℕ) := Index r → ℂ

def labelOf (a b : Mode r) : Index r := (a.2 - b.2, a.1, b.1)

theorem label_injective (a : Mode r) : Function.Injective (labelOf a) := by
  rintro ⟨j,q⟩ ⟨j',q'⟩ h
  simpa [labelOf, and_comm] using h

/-- Energy in column (j,p-l). Only the modes with the requested base
index contribute to the output for (l,i,j). -/
def rowKernel (E : Mode r → ℝ) (t : ℝ) (x : Index r) (a : Mode r) : ℝ :=
  if a.1 = x.2.1 then (weight t (E (x.2.2, a.2 - x.1)))⁻¹ else 0

theorem row_nonneg (E : Mode r → ℝ) {t : ℝ} (ht : 0 < t) (x : Index r) (a : Mode r) :
    0 ≤ rowKernel E t x a := by
  unfold rowKernel
  split
  · exact inv_nonneg.mpr (weight_pos ht _).le
  · exact le_rfl

theorem kernel_entry (E : Mode r → ℝ) (t : ℝ) (a b : Mode r) :
    rowKernel E t (labelOf a b) a = (weight t (E b))⁻¹ := by
  simp [rowKernel, labelOf]

def block (E : Mode r → ℝ) (t : ℝ) (out : Finset (Mode r)) (x : Index r) :=
  ∑ a ∈ out, rowKernel E t x a

/-- Regroup the whole squared matrix norm by transfer frequency and two
base indices, with no change to the physical input or output modes. -/
theorem group_rows {t : ℝ} (ht : 0 < t) (E : Mode r → ℝ) (out : Finset (Mode r))
    (A : Entries r) (hs : Summable (fun x => ‖A x‖ ^ 2 * block E t out x)) :
    ∃ D : Mode r → ℝ, (∑ a ∈ out, D a) = (∑' x, ‖A x‖ ^ 2 * block E t out x) ∧
    ∀ a ∈ out, ∀ s : Finset (Mode r),
      (∑ b ∈ s, ‖A (labelOf a b)‖ ^ 2 / weight t (E b)) ≤ D a := by
  let f (a : Mode r) (x : Index r) := ‖A x‖ ^ 2 * rowKernel E t x a
  have hn (a x) : 0 ≤ f a x := mul_nonneg (sq_nonneg _) (row_nonneg E ht _ _)
  have hf (a) (ha : a ∈ out) : Summable (f a) :=
    Summable.of_nonneg_of_le (hn a) (fun x => mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun b _ => row_nonneg E ht x b) ha) (sq_nonneg _)) hs
  refine ⟨fun a => ∑' x, f a x, ?_, ?_⟩
  · have h := hasSum_sum (f := f) (s := out) (fun a ha => (hf a ha).hasSum)
    simpa only [f, block, Finset.mul_sum] using h.tsum_eq.symm
  · intro a ha s
    have h := (hf a ha).sum_le_tsum (s.image (labelOf a)) (fun x _ => hn a x)
    rw [Finset.sum_image (label_injective a).injOn] at h
    simpa only [f, kernel_entry, div_eq_mul_inv] using h

open Classical in
/-- Unfold a *single scalar* phase sum. No matrix, trial-space information,
or series interchange is in this hypothesis. -/
structure Unfold {P : Drum n r} {M : Modes P} {e t : ℝ}
    (U : Removal M e t) : Prop where
  meas : ∀ x, Integrable (fun θ => block (P.energy θ) t (U.out θ) x)
  identity : ∀ x : Index r,
    (∫ θ, block (P.energy θ) t (U.out θ) x) =
    if radiusOK r e (P.eig x.2.1) ∧ P.eig x.2.1 ≤ 1 + 8*t then
      P.Q / (2*Real.pi)^r * angular r t (P.eig x.2.1) (P.eig x.2.2) (P.freq x.1)
    else 0

/-- Shifted shell estimate. Its constant may depend on the fixed planar cutoff. -/
def Angular (r : ℕ) (e C : ℝ) : Prop :=
  ∀ t, admissible e t → ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a ≤ 1 + 8*t →
    radiusOK r e a → ∀ l : X r, 0 < ‖l‖ →
    angular r t a b l / (2*Real.pi)^r ≤ C * t * psi r t * profile r t ‖l‖

def included (P : Drum n r) (e t : ℝ) (i : ℕ) :=
  radiusOK r e (P.eig i) ∧ P.eig i ≤ 1 + 8*t

open Classical

theorem Drum.eig_nonneg (P : Drum n r) : ∀ i, 0 ≤ P.eig i :=
  HeatDomain.eigenvalue_nonneg P.hn P.baseOpen P.baseNE

/-- The row identity is required only for finite-energy counted trials. -/
def Pairing {P : Drum n r} {M : Modes P} {e t : ℝ} (U : Removal M e t)
    (A : Entries r) :=
  ∀ θ, ∀ a ∈ U.out θ, ∀ v, HasSum
    (fun b => A (labelOf a b) * (M.trials θ).coeff b v) ((M.trials θ).coeff a v)

namespace Removal
variable {P : Drum n r} {M : Modes P} {e t : ℝ} (U : Removal M e t)

def term (A : Entries r) (x : Index r) (θ : Torus r) :=
  ‖A x‖ ^ 2 * block (P.energy θ) t (U.out θ) x

theorem nn (ht : 0 < t) (A : Entries r) (x θ) : 0 ≤ U.term A x θ :=
  mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => row_nonneg _ ht _ _)

theorem pointwise (ht : 0 < t) {A : Entries r} (hA : Pairing U A) (θ : Torus r)
    (hs : Summable (fun x => U.term A x θ)) :
    (P.q : ℝ) ≤ U.charge θ + 6 * ∑' x, U.term A x θ := by
  obtain ⟨D, hD, hd⟩ := group_rows ht (P.energy θ) (U.out θ) A hs
  have hc : (P.q : ℝ) ≤ ((U.cut θ).card : ℝ) + 6 * ∑ a ∈ U.out θ, D a := by
    refine phase_count ht (M.trials θ) (U.cut θ) (U.out θ) ?_ ?_
      (fun a b => A (labelOf a b)) D (hA θ) hd
    · exact fun i hi => Finset.mem_union_left _ ((M.mem _ _ _).2 hi)
    · intro i hi hj hk
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr (U.extra_cover θ i hi hj hk))
  rw [hD] at hc
  exact hc.trans (add_le_add_left (U.cut_le θ) _)

theorem mean_count (ht : 0 < t) (unf : Unfold U) {A : Entries r}
    (hA : Pairing U A) {K : ℝ}
    (hb : ∀ S : Finset (Index r), (∑ x ∈ S, ∫ θ, U.term A x θ) ≤ K) :
    (P.q : ℝ) ≤ (∫ θ, U.charge θ) + 6 * K := by
  obtain ⟨hi, hmean, hae⟩ := sum_mean (U.term A)
    (fun x => (unf.meas x).const_mul _) (U.nn ht A) hb
  have hint := integral_mono_ae (integrable_const (μ := volume) (P.q : ℝ))
    (U.charge_int.add (hi.const_mul 6))
    (hae.mono (fun θ hθ => U.pointwise ht hA θ hθ))
  simp only [Pi.add_apply] at hint
  rw [integral_add U.charge_int (hi.const_mul 6), integral_const_mul] at hint
  simpa using hint.trans (add_le_add_right (mul_le_mul_of_nonneg_left hmean
    (by norm_num : (0:ℝ) ≤ 6)) _)
end Removal


abbrev BaseL2 (P : Drum n r) := Lp ℂ 2 (volume.restrict P.base)

/-- The y-divergence multiplier on fibers, in the torus normalization. -/
def divCoeff (l : X r) (z : Fin r → ℂ) : ℂ :=
  Complex.I * ∑ j, (l j : ℂ) * z j

theorem divCoeff_sq (l : X r) (z : Fin r → ℂ) :
    ‖divCoeff l z‖ ^ 2 ≤ ‖l‖ ^ 2 * ∑ j, ‖z j‖ ^ 2 := by
  unfold divCoeff
  rw [norm_mul, Complex.norm_I, one_mul, EuclideanSpace.norm_sq_eq l]
  refine (pow_le_pow_left₀ (norm_nonneg _)
    (norm_sum_le Finset.univ (fun j => (l j : ℂ) * z j)) 2).trans ?_
  simp_rw [norm_mul, Complex.norm_real]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

/-- Slice an L² vector field in the last r coordinates. The product variable
is rescaled to the unit torus, the base variable ranges over kB. -/
abbrev Fibers (n r : ℕ) := X n → Fin r → Wave r

def fcoeff (P : Drum n r) (h : Fibers n r) (l : Lattice r) (x : X n) :=
  divCoeff (P.freq l) (fun j => UnitAddTorus.mFourierCoeff (h x j) l)

def squareMass (h : Fibers n r) (x : X n) :=
  ∑ j, ∫ y : Torus r, ‖h x j y‖ ^ 2

theorem fcoeff_zero (P : Drum n r) (h : Fibers n r) (l : Lattice r)
    (hz : ‖P.freq l‖ = 0) (x : X n) : fcoeff P h l x = 0 := by
  simp [fcoeff, divCoeff, norm_eq_zero.mp hz]

theorem fiber_parseval (P : Drum n r) (h : Fibers n r) (x : X n)
    (S : Finset (Lattice r)) :
    (∑ l ∈ S, ‖fcoeff P h l x‖ ^ 2 / ‖P.freq l‖ ^ 2) ≤ squareMass h x := by
  have point (l : Lattice r) : ‖fcoeff P h l x‖ ^ 2 / ‖P.freq l‖ ^ 2 ≤
      ∑ j, ‖UnitAddTorus.mFourierCoeff (h x j) l‖ ^ 2 := by
    rcases (norm_nonneg (P.freq l)).eq_or_lt with hz|hz
    · rw [← hz, zero_pow (by decide : 2 ≠ 0), div_zero]
      exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [div_le_iff₀ (by positivity), mul_comm]
    exact divCoeff_sq _ _
  refine (Finset.sum_le_sum (fun l _ => point l)).trans ?_
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun j _ => sum_le_hasSum S (fun _ _ => sq_nonneg _)
    (UnitAddTorus.hasSum_sq_mFourierCoeff (d := Fin r) (h x j))

/-- These data encode the base eigenbasis, the fiber field, its products with
the base modes and the low-energy diagonal bound used in Section 5. -/
structure Field (P : Drum n r) (C : ℝ) where
  h : Fibers n r
  phi : ℕ → BaseL2 P
  orth : Orthonormal ℂ phi
  g : Lattice r → ℕ → BaseL2 P
  mul : ∀ l i, ∀ᵐ x ∂volume.restrict P.base, g l i x = fcoeff P h l x * phi i x
  fint : ∀ l, IntegrableOn (fun x => ‖fcoeff P h l x‖ ^ 2) P.base
  diag : ∀ I : Finset ℕ, (∀ i ∈ I, P.eig i ≤ 2) →
    ∀ᵐ x ∂volume.restrict P.base, ∑ i ∈ I, ‖phi i x‖ ^ 2 ≤ C

namespace Field
variable {P : Drum n r} {C : ℝ} (F : Field P C)

def A (x : Index r) := inner ℂ (F.phi x.2.2) (F.g x.1 x.2.1)
def mass (l : Lattice r) := P.Q * ∫ x in P.base, ‖fcoeff P F.h l x‖ ^ 2

theorem mass_nn (l : Lattice r) : 0 ≤ F.mass l :=
  mul_nonneg P.Qpos.le (integral_nonneg fun _ => sq_nonneg _)

theorem mass_zero (l : Lattice r) (hz : ‖P.freq l‖ = 0) : F.mass l = 0 := by
  simp [mass, fcoeff_zero _ _ _ hz]

theorem torsion_fourier {T : ℝ} (hint : IntegrableOn (squareMass F.h) P.base)
    (hT : P.Q * (∫ x in P.base, squareMass F.h x) ≤ T)
    (S : Finset (Lattice r)) : (∑ l ∈ S, F.mass l / ‖P.freq l‖ ^ 2) ≤ T := by
  have hi (l) := (F.fint l).integrable.div_const (‖P.freq l‖ ^ 2)
  refine le_trans ?_ hT
  unfold mass
  simp_rw [mul_div_assoc, ← Finset.mul_sum, ← integral_div]
  apply mul_le_mul_of_nonneg_left _ P.Qpos.le
  rw [← integral_finsetSum _ (fun i _ => hi i)]
  exact integral_mono (integrable_finsetSum _ (fun i _ => hi i)) hint
    (fun x => fiber_parseval P F.h x S)

end Field


namespace Field
variable {P : Drum n r} {C : ℝ} (F : Field P C)

theorem base_norm (g : BaseL2 P) : ‖g‖ ^ 2 = (∫ x in P.base, ‖g x‖ ^ 2) := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), MeasureTheory.L2.inner_def]
  exact (integral_re (L2.integrable_inner (𝕜 := ℂ) g g)).symm.trans
    (integral_congr_ae (ae_of_all _ fun _ => inner_self_eq_norm_sq _))

theorem bessel_heat (l : Lattice r) (I J : Finset ℕ)
    (hi : ∀ i ∈ I, P.eig i ≤ 2) :
    P.Q * (∑ i ∈ I, ∑ j ∈ J, ‖F.A (l,i,j)‖ ^ 2) ≤ C * F.mass l := by
  have h1 : (∑ i ∈ I, ∑ j ∈ J, ‖F.A (l,i,j)‖ ^ 2) ≤ ∑ i ∈ I, ‖F.g l i‖ ^ 2 :=
    Finset.sum_le_sum fun i _ => F.orth.sum_inner_products_le (F.g l i)
  refine (mul_le_mul_of_nonneg_left h1 P.Qpos.le).trans ?_
  unfold mass
  rw [mul_left_comm C, ← integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ P.Qpos.le
  have hg (i) : Integrable (fun x => ‖F.g l i x‖ ^ 2) (volume.restrict P.base) :=
    (Lp.memLp (F.g l i)).norm.integrable_sq
  simp_rw [base_norm]
  rw [← integral_finsetSum _ (fun i _ => hg i)]
  apply integral_mono_ae (integrable_finsetSum _ (fun i _ => hg i))
    ((F.fint l).integrable.const_mul C)
  filter_upwards [F.diag I hi, ae_all_iff.mpr (F.mul l)] with x hx he
  simp_rw [he, norm_mul, mul_pow, ← Finset.mul_sum]
  rw [mul_comm C]
  exact mul_le_mul_of_nonneg_left hx (sq_nonneg _)

theorem A_zero (x : Index r) (h : ‖P.freq x.1‖ = 0) : F.A x = 0 := by
  have hz : F.g x.1 x.2.1 = 0 := by
    apply Lp.ext
    filter_upwards [F.mul x.1 x.2.1, Lp.coeFn_zero ℂ 2 (volume.restrict P.base)] with z hz hz'
    rw [hz, hz', fcoeff_zero _ _ _ h, zero_mul]
    rfl
  rw [A, hz, inner_zero_right]
end Field


namespace Removal
variable {P : Drum n r} {M : Modes P} {e t C : ℝ} (U : Removal M e t)
    (F : Field P C)

theorem entry_mean (unf : Unfold U) (ht : admissible e t) (ha : Angular r e C)
    (x : Index r) :
    (∫ θ, U.term F.A x θ) ≤
      if included P e t x.2.1 then
        C * t * psi r t * profile r t ‖P.freq x.1‖ * P.Q * ‖F.A x‖ ^ 2
      else 0 := by
  unfold term included
  rw [integral_const_mul, unf.identity]
  split
  · next hx =>
      rcases (norm_nonneg (P.freq x.1)).eq_or_lt with hz|hz
      · simp [F.A_zero x hz.symm]
      have hb := ha t ht _ _ (P.eig_nonneg x.2.1) (P.eig_nonneg x.2.2) hx.2 hx.1 _ hz
      refine Eq.trans_le ?_ (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hb P.Qpos.le) (sq_nonneg ‖F.A x‖))
      ring
  · simp

theorem block_mean (unf : Unfold U) (ht : admissible e t)
    (hC : 0 < C) (ha : Angular r e C) (l : Lattice r) (I J : Finset ℕ) :
    (∑ i ∈ I, ∑ j ∈ J, ∫ θ, U.term F.A (l,i,j) θ) ≤
    C * t * psi r t * C * (profile r t ‖P.freq l‖ * F.mass l) := by
  classical
  let K := C * t * psi r t * profile r t ‖P.freq l‖
  have h1 : 0 < t := ht.1
  have h2 : t ≤ 1 := by linarith [ht.2.1]
  have hK : 0 ≤ K := mul_nonneg (mul_pos (mul_pos hC h1) (psi_pos _ h1 h2)).le
    (profile_nonneg _ h1 (norm_nonneg _))
  let I' := I.filter (included P e t)
  have hb := F.bessel_heat l I' J (fun i hi => by
    have hh := (Finset.mem_filter.mp hi).2.2
    linarith [ht.2.1])
  have hh := mul_le_mul_of_nonneg_left hb hK
  refine le_trans ?_ (hh.trans_eq (by unfold K; ring))
  rw [← mul_assoc, Finset.mul_sum]
  unfold I'
  rw [Finset.sum_filter]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  simpa only [K, Finset.sum_ite_irrel, Finset.sum_const_zero] using
    Finset.sum_le_sum (s := J) (fun j _ => U.entry_mean F unf ht ha (l,i,j))

theorem finite_mean (unf : Unfold U) (ht : admissible e t)
    (hC : 0 < C) (ha : Angular r e C) {Y : ℝ}
    (control : ∀ L : Finset (Lattice r),
      psi r t * (∑ l ∈ L, profile r t ‖P.freq l‖ * F.mass l) ≤ Y)
    (S : Finset (Index r)) :
    (∑ x ∈ S, ∫ θ, U.term F.A x θ) ≤ C ^ 2 * t * Y := by
  classical
  let Ls := S.image Prod.fst
  let I := S.image (fun x => x.2.1)
  let J := S.image (fun x => x.2.2)
  have hsub : S ⊆ Ls ×ˢ (I ×ˢ J) := fun x hx =>
    Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hx,
      Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hx, Finset.mem_image_of_mem _ hx⟩⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun x _ _ => integral_nonneg (U.nn ht.1 F.A x))).trans ?_
  simp_rw [Finset.sum_product]
  refine (Finset.sum_le_sum fun l _ => U.block_mean F unf ht hC ha l I J).trans ?_
  rw [← Finset.mul_sum]
  linarith only [mul_le_mul_of_nonneg_left (control Ls) (mul_nonneg (sq_nonneg C) ht.1.le)]

end Removal

end Packing.Product
