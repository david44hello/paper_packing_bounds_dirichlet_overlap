-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Partial torsion, product Fourier modes and the two estimates of Section 5.
module
public import Packing.Core
public import Packing.Choice

@[expose] public noncomputable section
open MeasureTheory Set Filter
open scoped RealInnerProductSpace ComplexConjugate
namespace Packing.Product

variable {n r m : ℕ}

def energyY (n r : ℕ) (u : X (n + r) → ℝ) : ℝ :=
  ∫ x, ∑ j : Fin r, (fderiv ℝ u x (EuclideanSpace.single (Fin.natAdd n j) 1)) ^ 2

/-- Section 5. The zero test contributes zero, as in Packing.torsion. -/
def torsionY (n r : ℕ) (F : Set (X (n + r))) : ℝ :=
  sSup ((fun u : X (n + r) → ℝ => (∫ x, u x) ^ 2 / energyY n r u) ''
    (HeatDomain.testFunctions F : Set (X (n + r) → ℝ)))

theorem torsionY_nonneg (F : Set (X (n + r))) : 0 ≤ torsionY n r F := by
  apply Real.sSup_nonneg
  rintro _ ⟨u, _, rfl⟩
  exact div_nonneg (sq_nonneg _) (integral_nonneg fun _ =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _)

def vertical (n r : ℕ) (e : Fin m → X (n + r)) : Prop :=
  ∀ i j, e i (Fin.castAdd r j) = 0

/-- Theorem 5.1. One positive constant works for both estimates and all splits of d. -/
def Bound : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∃ c : ℝ, 0 < c ∧
  ∀ (n r : ℕ), n + r = d → 1 ≤ n → 2 ≤ r →
  ∀ (B : Set (X n)), IsOpen B → Bornology.IsBounded B → B.Nonempty →
  ∀ (R : ℝ), 0 < R → ∀ (F : Set (X (n + r))), IsOpen F → F.Nonempty →
  F ⊆ productBox B r R → ∀ (k : ℝ), 0 < k →
  let V := vol (productBox B r R)
  let ratio := N F (k ^ 2) / (L d * k ^ d * V)
  ratio ≤ 1 - c * gain r (k ^ 2 * torsionY n r F / V) ∧
  ∀ (m : ℕ) (P : Fin m → Set (X (n + r))) (e : Fin m → X (n + r)),
    pieces F P e → vertical n r e →
    ratio ≤ 1 - c * chordGain r (k * chords P e / V)

abbrev Lattice (r : ℕ) := Fin r → ℤ
abbrev Mode (r : ℕ) := ℕ × Lattice r
abbrev Torus (r : ℕ) := UnitAddTorus (Fin r)
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
abbrev Wave (r : ℕ) := Lp ℂ 2 (volume : Measure (Torus r))

/-- After projecting onto base eigenfunctions, remove the phase by modulation
and use the unit torus in y. The remaining indices are (i,p). -/
def fourier (v : ℕ → Wave r) (a : Mode r) : ℂ :=
  UnitAddTorus.mFourierCoeff (v a.1) a.2

theorem product_parseval (v : ℕ → Wave r) {b : ℝ}
    (h : HasSum (fun i => ∫ y : Torus r, ‖v i y‖ ^ 2) b) :
    HasSum (fun a => ‖fourier v a‖ ^ 2) b := by
  have hf (i : ℕ) := UnitAddTorus.hasSum_sq_mFourierCoeff (d := Fin r) (v i)
  have hs : Summable (fun a => ‖fourier v a‖ ^ 2) :=
    (summable_prod_of_nonneg fun _ => sq_nonneg _).2
      ⟨fun i => (hf i).summable, by simpa only [fourier, fun i => (hf i).tsum_eq] using h.summable⟩
  rw [← (hs.hasSum.prod_fiberwise (g := fun i => ∫ y : Torus r, ‖v i y‖ ^ 2) hf).unique h]
  exact hs.hasSum

theorem product_expansion (v : ℕ → Wave r) (i : ℕ) :
    HasSum (fun p => fourier v (i, p) • UnitAddTorus.mFourierLp 2 p) (v i) :=
  UnitAddTorus.hasSum_mFourier_series_L2 (v i)



def weight (t E : ℝ) := 1 + |E - 1| / t

theorem weight_pos {t : ℝ} (ht : 0 < t) (E : ℝ) : 0 < weight t E := by
  unfold weight
  positivity

/-- The two spectral estimates after imposing the linear conditions.
No summability of the weighted coefficients needs to be assumed. -/
theorem band {ι : Type*} {t b a : ℝ} (ht : 0 < t) (hab : a ≤ b)
    (E : ι → ℝ) (u : ι → ℂ) (out : Finset ι)
    (mass : HasSum (fun i => ‖u i‖ ^ 2) b)
    (energy : HasSum (fun i => E i * ‖u i‖ ^ 2) a)
    (low : ∀ i, E i ≤ 1 - t → u i = 0)
    (shell : ∀ i, 1 - t < E i → E i ≤ 1 + 8 * t → i ∉ out → u i = 0) :
    b ≤ 2 * ∑ i ∈ out, ‖u i‖ ^ 2 ∧
    ∀ s : Finset ι, ∑ i ∈ s, weight t (E i) * ‖u i‖ ^ 2 ≤ 3 * b := by
  classical
  have diff := (energy.sub mass).div_const t
  have hdiff : (a - b) / t ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hab) ht.le
  constructor
  · have sm : HasSum (fun i => if i ∈ out then ‖u i‖ ^ 2 else 0)
        (∑ i ∈ out, ‖u i‖ ^ 2) := by
      simpa using hasSum_sum_of_ne_finset_zero
        (f := fun i => if i ∈ out then ‖u i‖ ^ 2 else 0) (s := out)
        (fun i hi => ite_eq_right hi)
    have h : b ≤ 2 * (∑ i ∈ out, ‖u i‖ ^ 2) + (a - b) / t := by
      refine hasSum_le (fun i => ?_) mass ((sm.mul_left 2).add diff)
      rcases le_or_gt (E i) (1 - t) with hi|hi
      · simp [low i hi]
      by_cases hm : i ∈ out
      · rw [ite_eq_left hm, ← sub_le_iff_le_add', le_div_iff₀ ht]
        nlinarith only [mul_le_mul_of_nonneg_right hi.le (sq_nonneg ‖u i‖)]
      rw [ite_eq_right hm]
      rcases le_or_gt (E i) (1 + 8 * t) with hj|hj
      · simp [shell i hi hj hm]
      rw [mul_zero, zero_add, le_div_iff₀ ht]
      nlinarith only [mul_le_mul_of_nonneg_right (show 1 + t ≤ E i by linarith)
        (sq_nonneg ‖u i‖)]
    exact h.trans (add_le_of_nonpos_right hdiff)
  · intro s
    have major (i : ι) : weight t (E i) * ‖u i‖ ^ 2 ≤
        3 * ‖u i‖ ^ 2 + (E i * ‖u i‖ ^ 2 - ‖u i‖ ^ 2) / t := by
      rcases le_or_gt (E i) (1 - t) with hi|hi
      · simp [low i hi]
      have hw : weight t (E i) ≤ 3 + (E i - 1) / t := by
        unfold weight
        have hx : |E i - 1| / t - (E i - 1) / t ≤ 2 := by
          rw [← sub_div, div_le_iff₀ ht]
          exact sub_le_iff_le_add.mpr (abs_le.mpr ⟨by linarith, by linarith⟩)
        linarith
      exact (mul_le_mul_of_nonneg_right hw (sq_nonneg ‖u i‖)).trans_eq (by ring)
    refine (Finset.sum_le_sum fun i _ => major i).trans ?_
    exact (sum_le_hasSum s (fun i _ => le_trans
      (mul_nonneg (weight_pos ht _).le (sq_nonneg _)) (major i)) ((mass.mul_left 3).add diff)).trans
      (add_le_of_nonpos_right hdiff)


/-- Weighted Cauchy-Schwarz followed by passage to the product expansion. -/
theorem row_bound {ι : Type*} {t b D : ℝ} (ht : 0 < t)
    (E : ι → ℝ) (u A : ι → ℂ) {z : ℂ} (hz : HasSum (fun i => A i * u i) z)
    (hu : ∀ s : Finset ι, ∑ i ∈ s, weight t (E i) * ‖u i‖ ^ 2 ≤ b)
    (hD : ∀ s : Finset ι, ∑ i ∈ s, ‖A i‖ ^ 2 / weight t (E i) ≤ D) :
    ‖z‖ ^ 2 ≤ D * b := by
  have hnl : 0 ≤ D := by simpa using hD ∅
  apply le_of_tendsto ((show Tendsto _ _ _ from hz).norm.pow 2)
  filter_upwards with s
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le s (fun i => A i * u i)) 2).trans ?_
  refine le_trans ?_ (mul_le_mul (hD s) (hu s)
    (Finset.sum_nonneg fun i _ => mul_nonneg (weight_pos ht _).le (sq_nonneg _)) hnl)
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s
    (fun i _ => div_nonneg (sq_nonneg _) (weight_pos ht _).le)
    (fun i _ => mul_nonneg (weight_pos ht _).le (sq_nonneg _)) ?_
  intro i _
  rw [norm_mul, mul_pow, ← mul_assoc, div_mul_cancel₀ _ (weight_pos ht _).ne']

/-- Use the Riesz representative of each row to sum the bound on an
orthonormal basis. This avoids assuming that weighting preserves orthogonality. -/
theorem trace_bound {V ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] (out : Finset ι) (C : ι → V →ₗ[ℂ] ℂ) (D : ι → ℝ)
    (hD : ∀ i ∈ out, 0 ≤ D i)
    (mass : ∀ v, ‖v‖ ^ 2 ≤ 2 * ∑ i ∈ out, ‖C i v‖ ^ 2)
    (bound : ∀ i ∈ out, ∀ v, ‖C i v‖ ^ 2 ≤ D i * (3 * ‖v‖ ^ 2)) :
    (Module.finrank ℂ V : ℝ) ≤ 6 * ∑ i ∈ out, D i := by
  let b := stdOrthonormalBasis ℂ V
  have each (i) (hi : i ∈ out) : ∑ j, ‖C i (b j)‖ ^ 2 ≤ 3 * D i := by
    let w := (InnerProductSpace.toDual ℂ V).symm (C i).toContinuousLinearMap
    have hw (x : V) : inner ℂ w x = C i x := InnerProductSpace.toDual_symm_apply
    simp_rw [← hw, b.sum_sq_norm_inner_left]
    by_cases h : w = 0
    · simpa [h] using mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) (hD i hi)
    have aux := bound i hi w
    rw [← hw, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
      abs_of_nonneg (norm_nonneg _)] at aux
    exact le_of_mul_le_mul_right (by nlinarith only [aux]) (by positivity : 0 < ‖w‖ ^ 2)
  have total := Finset.sum_le_sum (s := Finset.univ) (fun j _ => mass (b j))
  simp only [b.norm_eq_one, one_pow, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, ← Finset.mul_sum] at total
  rw [Finset.sum_comm] at total
  have aux := Finset.sum_le_sum each
  rw [← Finset.mul_sum] at aux
  linarith


abbrev Trials (q : ℕ) := EuclideanSpace ℂ (Fin q)

/-- Data required of the zero extension at one phase. In particular we ask
for the base Parseval identity before applying the torus transform. -/
structure Expansion (q : ℕ) (E : Mode r → ℝ) where
  wave : Trials q → ℕ → Wave r
  coeff : Mode r → Trials q →ₗ[ℂ] ℂ
  coeff_eq : ∀ v i, coeff i v = fourier (wave v) i
  base : ∀ v, HasSum (fun i => ∫ y : Torus r, ‖wave v i y‖ ^ 2) (‖v‖ ^ 2)
  energy : ∀ v, ∃ a : ℝ, a ≤ ‖v‖ ^ 2 ∧
    HasSum (fun i => E i * ‖coeff i v‖ ^ 2) a

section TrialEstimates
variable {q : ℕ} {E : Mode r → ℝ}

theorem Expansion.mass (T : Expansion q E) (v : Trials q) :
    HasSum (fun i => ‖T.coeff i v‖ ^ 2) (‖v‖ ^ 2) := by
  simp_rw [T.coeff_eq]
  exact product_parseval _ (T.base v)

def restriction (T : Expansion q E) (cut : Finset (Mode r)) :
    Trials q →ₗ[ℂ] (↥cut → ℂ) := LinearMap.pi fun i => T.coeff i

theorem rank_cut (T : Expansion q E) (cut : Finset (Mode r)) :
    q ≤ cut.card + Module.finrank ℂ (restriction T cut).ker := by
  have h := (restriction T cut).finrank_range_add_finrank_ker
  have hr := (restriction T cut).range.finrank_le
  simp only [Trials, finrank_euclideanSpace, Fintype.card_fin] at h
  simp only [Module.finrank_pi, Fintype.card_coe] at hr
  exact h.ge.trans (Nat.add_le_add_right hr _)

theorem zero_cut (T : Expansion q E) (cut : Finset (Mode r))
    (v : (restriction T cut).ker) (i : Mode r) (hi : i ∈ cut) :
    T.coeff i v.val = 0 :=
  congrFun (LinearMap.mem_ker.mp v.property) ⟨i, hi⟩

/-- The count through one is at most the number of product modes through one. -/
theorem count_one (T : Expansion q E) (cut : Finset (Mode r))
    (h : ∀ i, E i ≤ 1 → i ∈ cut) : q ≤ cut.card := by
  have inj : Function.Injective (restriction T cut) := by
    refine (injective_iff_map_eq_zero _).mpr ?_
    intro v hv
    obtain ⟨a, ha, he⟩ := T.energy v
    by_contra hne
    have hv' : ∃ i, T.coeff i v ≠ 0 := by
      by_contra! hz
      have hm := (T.mass v).tsum_eq
      simp [hz] at hm
      exact (ne_of_gt (by positivity : 0 < ‖v‖ ^ 2)) hm.symm
    have gt (i) (hi : T.coeff i v ≠ 0) : 1 < E i := by
      by_contra! he'
      exact hi (congrFun hv ⟨i, h i he'⟩)
    obtain ⟨i, hi⟩ := hv'
    refine (not_lt_of_ge ha) ?_
    rw [← (T.mass v).tsum_eq, ← he.tsum_eq]
    refine Summable.tsum_lt_tsum (fun j => ?_) (i := i) ?_ (T.mass v).summable he.summable
    · by_cases hj : T.coeff j v = 0
      · simp [hj]
      exact le_mul_of_one_le_left (sq_nonneg _) (gt j hj).le
    · exact lt_mul_of_one_lt_left (by positivity) (gt i hi)
  simpa [Trials] using LinearMap.finrank_le_finrank_of_injective inj

theorem subspace_trace {V ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] (K : Submodule ℂ V) (out : Finset ι)
    (C : ι → V →ₗ[ℂ] ℂ) (D : ι → ℝ)
    (hD : ∀ i ∈ out, 0 ≤ D i)
    (mass : ∀ v ∈ K, ‖v‖ ^ 2 ≤ 2 * ∑ i ∈ out, ‖C i v‖ ^ 2)
    (bound : ∀ i ∈ out, ∀ v ∈ K, ‖C i v‖ ^ 2 ≤ D i * (3 * ‖v‖ ^ 2)) :
    (Module.finrank ℂ K : ℝ) ≤ 6 * ∑ i ∈ out, D i :=
  trace_bound out (fun i => (C i).comp K.subtype) D hD
    (fun v => mass v.val v.property) (fun i hi v => bound i hi v.val v.property)

/-- Shell projection and divergence rows imply the factor six in Section 5. -/
theorem phase_count {t : ℝ} (ht : 0 < t) (T : Expansion q E)
    (cut out : Finset (Mode r))
    (low : ∀ i, E i ≤ 1 - t → i ∈ cut)
    (shell : ∀ i, 1 - t < E i → E i ≤ 1 + 8 * t → i ∉ out → i ∈ cut)
    (A : Mode r → Mode r → ℂ) (D : Mode r → ℝ)
    (equation : ∀ i ∈ out, ∀ v, HasSum (fun j => A i j * T.coeff j v) (T.coeff i v))
    (rows : ∀ i ∈ out, ∀ s : Finset (Mode r),
      ∑ j ∈ s, ‖A i j‖ ^ 2 / weight t (E j) ≤ D i) :
    (q : ℝ) ≤ cut.card + 6 * ∑ i ∈ out, D i := by
  have estimates (v) (hv : v ∈ (restriction T cut).ker) :
      ‖v‖ ^ 2 ≤ 2 * ∑ i ∈ out, ‖T.coeff i v‖ ^ 2 ∧
      ∀ s : Finset (Mode r), ∑ i ∈ s, weight t (E i) * ‖T.coeff i v‖ ^ 2 ≤ 3 * ‖v‖ ^ 2 := by
    obtain ⟨a, ha, he⟩ := T.energy v
    exact band ht ha E (fun i => T.coeff i v) out (T.mass v) he
      (fun i hi => zero_cut T cut ⟨v, hv⟩ i (low i hi))
      (fun i hi hj hk => zero_cut T cut ⟨v, hv⟩ i (shell i hi hj hk))
  have hq := Nat.cast_le (α := ℝ) |>.mpr (rank_cut T cut)
  rw [Nat.cast_add] at hq
  refine hq.trans (add_le_add_right ?_ _)
  exact subspace_trace (restriction T cut).ker out T.coeff D
    (fun i hi => by simpa using rows i hi ∅) (fun v hv => (estimates v hv).1)
    (fun i hi v hv => row_bound ht E (fun j => T.coeff j v)
      (A i) (equation i hi v) (estimates v hv).2 (rows i hi))


end TrialEstimates

/-- Berezin's inequality, the external input cited in the low-mode paragraph.
Only the Riesz orders at least one are used. -/
def Berezin : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ B : Set (X n), IsOpen B → Bornology.IsBounded B →
  B.Nonempty → ∀ γ : ℝ, 1 ≤ γ → ∀ b : ℝ, 0 < b →
    HeatDomain.rieszMean γ B b ≤ Weyl γ n * vol B * b ^ (γ + (n : ℝ) / 2)

theorem weyl_pos (n : ℕ) {γ : ℝ} (hγ : 0 ≤ γ) : 0 < Weyl γ n := by
  unfold Weyl
  exact div_pos (Real.Gamma_pos_of_pos (by positivity))
    (mul_pos (by positivity) (Real.Gamma_pos_of_pos (by positivity)))

theorem weyl_product (n r : ℕ) : L r * Weyl ((r : ℝ)/2) n = L (n + r) := by
  have hg := Real.Gamma_pos_of_pos (show 0 < 1 + (r : ℝ) / 2 by positivity)
  unfold L Weyl
  push_cast
  rw [add_zero, show ((n : ℝ) + r) / 2 = r / 2 + (n : ℝ) / 2 by ring,
    Real.rpow_add (by positivity : 0 < 4 * Real.pi), ← add_assoc]
  field_simp

/-- The triangular second difference of a single Riesz summand. -/
theorem triangle (e x : ℝ) (_he : 0 < e) :
    (if |x - 1| ≤ e then e else 0) ≤
      max (1 + 2*e - x) 0 + max (1 - 2*e - x) 0 - 2 * max (1 - x) 0 := by
  split_ifs with h
  · obtain ⟨hl, hu⟩ := abs_le.mp h
    rcases le_total x 1 with hx|hx
    · rw [max_eq_left (by linarith : 0 ≤ 1 - x)]
      linarith [le_max_left (1 + 2*e - x) 0, le_max_right (1 - 2*e - x) 0]
    · rw [max_eq_right (by linarith : 1 - x ≤ 0)]
      linarith [le_max_left (1 + 2*e - x) 0, le_max_right (1 - 2*e - x) 0]
  · rcases le_total x 1 with hx|hx
    · rw [max_eq_left (by linarith : 0 ≤ 1 - x)]
      linarith [le_max_left (1 + 2*e - x) 0, le_max_left (1 - 2*e - x) 0]
    · rw [max_eq_right (by linarith : 1 - x ≤ 0)]
      linarith [le_max_right (1 + 2*e - x) 0, le_max_right (1 - 2*e - x) 0]

theorem power_quadratic {p x : ℝ} (hp : 0 ≤ p) (hx : -1 < x) (h : |x * p| ≤ 1) :
    (1 + x) ^ p ≤ 1 + x * p + (x * p)^2 := by
  rw [Real.rpow_def_of_pos (by linarith : 0 < 1 + x)]
  exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (Real.log_one_add_le_self hx) hp)).trans (by
      linarith [(abs_le.mp (Real.abs_exp_sub_one_sub_id_le h)).2])

def smallCost (C p : ℝ) := 8 * C * p^2 + 2

/-- For small deficit the number of base energies near one is O(e times volume).
The set I can be any finite subset of the window. -/
theorem near_count {p C V e : ℝ} (hp : 0 ≤ p) (hC : 0 ≤ C) (hV : 0 ≤ V)
    (he : 0 < e) (hs : 2 * e < 1) (hsp : 2 * e * p ≤ 1)
    (D : ℝ) (x : ℕ → ℝ) (I : Finset ℕ)
    (hI : ∀ i ∈ I, |x i - 1| ≤ e)
    (hD : ∀ b : ℝ, 0 < b → ∃ u : ℝ, HasSum (fun i => max (b - x i) 0) u ∧
      u ≤ C * V * b ^ p)
    (hcenter : HasSum (fun i => max (1 - x i) 0) D)
    (hgap : C * V - D ≤ e^2 * V) :
    (I.card : ℝ) ≤ smallCost C p * e * V := by
  obtain ⟨u, hu, hub⟩ := hD (1 + 2*e) (by linarith)
  obtain ⟨v, hv, hvb⟩ := hD (1 - 2*e) (by linarith)
  have hd := (hu.add hv).sub (hcenter.mul_left 2)
  have htri : (I.card : ℝ) * e ≤ u + v - 2 * D := by
    have hsum := sum_le_hasSum I (fun i _ =>
      (show 0 ≤ (if |x i - 1| ≤ e then e else 0) by split <;> positivity).trans
        (triangle e (x i) he)) hd
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact (Finset.sum_le_sum (fun i hi => by
      simpa [hI i hi] using triangle e (x i) he)).trans hsum
  have hp1 := hub.trans (mul_le_mul_of_nonneg_left
    (power_quadratic hp (by linarith : -1 < 2*e)
      (by rw [abs_of_nonneg (by positivity)]; exact hsp)) (mul_nonneg hC hV))
  rw [sub_eq_add_neg] at hvb
  have hp2 := hvb.trans (mul_le_mul_of_nonneg_left
    (power_quadratic hp (by linarith : -1 < -(2*e))
      (by rw [neg_mul, abs_neg, abs_of_nonneg (by positivity)]; exact hsp)) (mul_nonneg hC hV))
  apply le_of_mul_le_mul_right _ he
  unfold smallCost
  linarith


/-- We normalize momenta by k throughout. The base is kB, the free side is kR. -/
structure Drum (n r : ℕ) where
  hn : 1 ≤ n
  hr : 2 ≤ r
  B : Set (X n)
  ho : IsOpen B
  hb : Bornology.IsBounded B
  hne : B.Nonempty
  R : ℝ
  hR : 0 < R
  F : Set (X (n+r))
  hF : IsOpen F
  ne : F.Nonempty
  sub : F ⊆ productBox B r R
  k : ℝ
  hk : 0 < k

namespace Drum
variable (P : Drum n r)
def base := dilate P.k P.B
def V := vol (productBox P.B r P.R)
def W := vol P.base
def Q := (P.k * P.R) ^ r
def Z := L (n+r) * P.k ^ (n+r) * P.V
def q := HeatDomain.count P.F (P.k ^ 2)
def eig := HeatDomain.eigenvalue P.base
def D (b : ℝ) := HeatDomain.rieszMean 1 P.base b
def gap := Weyl 1 n * P.W - P.D 1

theorem baseOpen : IsOpen P.base := isOpenMap_smul₀ P.hk.ne' P.B P.ho
theorem baseBound : Bornology.IsBounded P.base := P.hb.smul₀ P.k
theorem baseNE : P.base.Nonempty := P.hne.image _
theorem Wpos : 0 < P.W :=
  ENNReal.toReal_pos (P.baseOpen.measure_pos volume P.baseNE).ne' P.baseBound.measure_lt_top.ne
theorem Qpos : 0 < P.Q := pow_pos (mul_pos P.hk P.hR) _
theorem Dsum (b : ℝ) : HasSum (fun i => max (b - P.eig i) 0) (P.D b) := by
  simpa only [Real.rpow_one, eig, D] using HeatDomain.hasSum_riesz P.hn P.baseOpen
    P.baseNE P.baseBound.measure_lt_top.ne (show (0 : ℝ) < 1 by norm_num) b

def freq (l : Lattice r) : X r :=
  WithLp.toLp 2 (fun j => (2 * Real.pi / (P.k * P.R)) * (l j : ℝ))

def momentum (θ : Torus r) (l : Lattice r) : X r :=
  WithLp.toLp 2 (fun j => (2 * Real.pi / (P.k * P.R)) *
    ((AddCircle.equivIoc 1 0 (θ j)).val + (l j : ℝ)))

def energy (θ : Torus r) (i : Mode r) := P.eig i.1 + ‖P.momentum θ i.2‖ ^ 2
end Drum

def radiusOK (r : ℕ) (e a : ℝ) : Prop := r ≠ 2 ∨ a < 1 - e

def shellSet (t a : ℝ) (r : ℕ) : Set (X r) :=
  {p | 1 - 5*t ≤ ‖p‖ ^ 2 + a ∧ ‖p‖ ^ 2 + a ≤ 1 + 8*t}

def angular (r : ℕ) (t a b : ℝ) (l : X r) :=
  ∫ p in shellSet t a r, (weight t (‖p - l‖ ^ 2 + b))⁻¹

/-- Dimensionless tuning conditions for the planar removal. -/
structure Window (n r : ℕ) (e : ℝ) : Prop where
  pos : 0 < e
  small : 2 * e < 1
  power : 2 * e * (1 + n / (2 : ℝ)) ≤ 1
  cost : 13 * L 2 * smallCost (Weyl 1 n) (1 + n / (2 : ℝ)) * e ≤ L (n+r) / 4

def admissible (e t : ℝ) := 0 < t ∧ t < 1 / 32 ∧ t < e / 16

/-- The phase-unfolding data for the low modes. The exact mean formula
is separate from the Berezin bound on the base. -/
structure Modes (P : Drum n r) where
  volume_eq : P.k ^ (n+r) * P.V = P.Q * P.W
  trials : ∀ θ, Expansion P.q (P.energy θ)
  low : ℝ → Torus r → Finset (Mode r)
  mem : ∀ a θ i, i ∈ low a θ ↔ P.energy θ i ≤ a
  integrable : ∀ a, Integrable (fun θ => ((low a θ).card : ℝ))
  unfold_low : ∀ a, 0 < a → (∫ θ, ((low a θ).card : ℝ)) =
    P.Q * L r * HeatDomain.rieszMean ((r : ℝ)/2) P.base a

namespace Modes
variable {P : Drum n r} (M : Modes P)
include M

theorem normalization : P.Z = L (n+r) * P.Q * P.W := by
  rw [Drum.Z, mul_assoc, M.volume_eq, mul_assoc]

theorem Zpos : 0 < P.Z := by
  rw [M.normalization]
  exact mul_pos (mul_pos (weyl_pos _ le_rfl) P.Qpos) P.Wpos

theorem low_avg (hb : Berezin) {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    (∫ θ, ((M.low (1 - t) θ).card : ℝ)) ≤ P.Z * (1 - t) := by
  have ha : 0 < 1 - t := by linarith
  have hr : 1 ≤ (r : ℝ) / 2 := by
    have := P.hr
    exact (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr (by norm_num; exact_mod_cast this)
  have hp := Real.rpow_le_self_of_le_one ha.le (by linarith : 1 - t ≤ 1)
    (show 1 ≤ (r : ℝ)/2 + (n : ℝ)/2 from hr.trans (le_add_of_nonneg_right (by positivity)))
  rw [M.unfold_low _ ha, M.normalization, ← weyl_product]
  have hL : 0 < L r := weyl_pos _ le_rfl
  refine (mul_le_mul_of_nonneg_left
    (hb n P.hn P.base P.baseOpen P.baseBound P.baseNE _ hr _ ha)
      (mul_pos P.Qpos hL).le).trans ?_
  have hw := weyl_pos n (show 0 ≤ (r : ℝ)/2 by positivity)
  have h := mul_le_mul_of_nonneg_left hp (mul_nonneg
    (mul_nonneg (mul_pos P.Qpos hL).le hw.le) P.Wpos.le)
  unfold Drum.W at h ⊢
  linarith only [h]

theorem count_at_one : (P.q : ℝ) ≤ (∫ θ, ((M.low 1 θ).card : ℝ)) := by
  have h := integral_mono (integrable_const (μ := volume) (P.q : ℝ))
    (M.integrable 1) (fun θ => Nat.cast_le.mpr (count_one (M.trials θ) (M.low 1 θ)
      (fun i hi => (M.mem 1 θ i).2 hi)))
  simpa using h

theorem planar_large (hr : r = 2) {e : ℝ} (he : e^2 * P.W ≤ P.gap) :
    (P.q : ℝ) ≤ P.Z - P.Q * L 2 * (e^2 * P.W) := by
  have h := M.count_at_one
  rw [M.unfold_low 1 one_pos] at h
  have hq := P.Qpos
  rw [M.normalization, ← weyl_product]
  subst r
  norm_num at h ⊢
  have hL : 0 < L 2 := weyl_pos _ le_rfl
  have aux := mul_le_mul_of_nonneg_left he (mul_pos hq hL).le
  unfold Drum.gap Drum.D at aux
  unfold Drum.W at aux ⊢
  linarith only [h, aux]
end Modes


/-- The geometry of the shell cut. The extra planar rows are counted separately
for each base index. Their mean bound is the area of a squared-width 13t annulus
times the density of the reciprocal lattice. -/
structure Removal {P : Drum n r} (M : Modes P) (e t : ℝ) where
  out : Torus r → Finset (Mode r)
  out_mem : ∀ θ i, i ∈ out θ ↔ radiusOK r e (P.eig i.1) ∧
    1 - 5*t ≤ P.energy θ i ∧ P.energy θ i ≤ 1 + 8*t
  I : Finset ℕ
  near : ∀ i ∈ I, |P.eig i - 1| ≤ e
  only : r ≠ 2 → I = ∅
  extra : ℕ → Torus r → Finset (Mode r)
  extra_cover : ∀ θ i, 1 - t < P.energy θ i → P.energy θ i ≤ 1 + 8*t →
    i ∉ out θ → ∃ j ∈ I, i ∈ extra j θ
  meas : ∀ j ∈ I, Integrable (fun θ => ((extra j θ).card : ℝ))
  planar : ∀ j ∈ I, (∫ θ, ((extra j θ).card : ℝ)) ≤ P.Q * 13 * L 2 * t

namespace Removal
variable {P : Drum n r} {M : Modes P} {e t : ℝ} (U : Removal M e t)

def cut (θ : Torus r) := M.low (1-t) θ ∪ U.I.biUnion (fun i => U.extra i θ)
def charge (θ : Torus r) :=
  ((M.low (1-t) θ).card : ℝ) + ∑ i ∈ U.I, ((U.extra i θ).card : ℝ)

theorem cut_le (θ : Torus r) : ((U.cut θ).card : ℝ) ≤ U.charge θ := by
  unfold cut charge
  exact_mod_cast (Finset.card_union_le _ _).trans
    (Nat.add_le_add_left (Finset.card_biUnion_le) _)

theorem charge_int : Integrable U.charge := (M.integrable _).add
  (integrable_finsetSum _ U.meas)

theorem extra_avg (hb : Berezin) (w : Window n r e) (ht : 0 < t)
    (gap : r = 2 → P.gap ≤ e^2 * P.W) :
    (∫ θ, ∑ i ∈ U.I, ((U.extra i θ).card : ℝ)) ≤ P.Z * t / 4 := by
  have hz := M.Zpos
  by_cases hr : r = 2
  · have hC := weyl_pos n (show (0 : ℝ) ≤ 1 by norm_num)
    have hI := near_count (show 0 ≤ 1 + n / (2 : ℝ) by positivity) hC.le P.Wpos.le w.pos
      w.small w.power (P.D 1) P.eig U.I U.near
      (fun b hb' => ⟨P.D b, P.Dsum b, hb n P.hn P.base P.baseOpen P.baseBound
        P.baseNE 1 le_rfl b hb'⟩) (P.Dsum 1) (gap hr)
    rw [integral_finsetSum _ U.meas, M.normalization]
    have hQ := P.Qpos
    have hL : 0 < L 2 := weyl_pos _ le_rfl
    have h := Finset.sum_le_sum U.planar
    rw [Finset.sum_const, nsmul_eq_mul] at h
    refine h.trans ((mul_le_mul_of_nonneg_right hI (by positivity)).trans ?_)
    linarith only [mul_le_mul_of_nonneg_right w.cost
      (show 0 ≤ P.Q * P.W * t from mul_nonneg (mul_pos hQ P.Wpos).le ht.le)]
  · simpa [U.only hr] using (show 0 ≤ P.Z * t / 4 by positivity)

theorem charge_avg (hb : Berezin) (w : Window n r e) (ht : admissible e t)
    (gap : r = 2 → P.gap ≤ e^2 * P.W) :
    (∫ θ, U.charge θ) ≤ P.Z * (1 - 3*t/4) := by
  unfold charge
  rw [integral_add (M.integrable _) (integrable_finsetSum _ U.meas)]
  linarith only [M.low_avg hb ht.1 (by linarith [ht.2.1]), U.extra_avg hb w ht.1 gap]

end Removal

end Packing.Product
