-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Parseval bounds for the affine cut and its remainder in product coordinates.
module
public import Packing.Core
public import Packing.FiberChord.Split

@[expose] public noncomputable section
open MeasureTheory Set Filter
open scoped RealInnerProductSpace ContDiff
namespace Packing.FiberChord
open Packing.Product
variable {n r m : ℕ} {P : Drum n r} {C : ℝ}

local instance growthMeasure : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance growthProb : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- Parseval for a vector field, after restricting the derivative to a ball. -/
theorem low_parseval (P : Drum n r) (f : Fibers n r) (x : X n)
    (S : Finset (Lattice r)) {s : ℝ} (hs : ∀ l ∈ S, ‖P.freq l‖ ≤ s) :
    (∑ l ∈ S, ‖fcoeff P f l x‖ ^ 2) ≤ s ^ 2 * squareMass f x := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (fiber_parseval P f x S) (sq_nonneg s))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun l hl => ?_
  rcases (norm_nonneg (P.freq l)).eq_or_lt with h|h
  · simp [fcoeff_zero P f l h.symm]
  have hm := pow_le_pow_left₀ h.le (hs l hl) 2
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hm (div_nonneg (sq_nonneg _) (sq_nonneg _)))
  rw [mul_comm,div_mul_cancel₀ _ (by positivity)]

/-- The scalar slope occupies one component of the auxiliary vector field. -/
theorem scalar_parseval (a : Fibers n r) (x : X n) (j : Fin r) (S : Finset (Lattice r)) :
    (∑ l ∈ S, ‖UnitAddTorus.mFourierCoeff (a x j) l‖ ^ 2) ≤ squareMass a x := by
  refine (sum_le_hasSum S (fun _ _ => sq_nonneg _)
    (UnitAddTorus.hasSum_sq_mFourierCoeff (d := Fin r) (a x j))).trans ?_
  exact Finset.single_le_sum (f := fun i => ∫ y : Torus r, ‖a x i y‖ ^ 2)
    (fun _ _ => integral_nonneg fun _ => sq_nonneg _) (Finset.mem_univ j)

theorem split_sq (a b : ℂ) : ‖a + b‖ ^ 2 ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2).trans ?_
  nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

theorem combined_parseval (P : Drum n r) (f d a : Fibers n r) (x : X n) (j : Fin r)
    (hsplit : ∀ l, fcoeff P f l x = fcoeff P d l x + UnitAddTorus.mFourierCoeff (a x j) l)
    (S : Finset (Lattice r)) {s : ℝ} (hs : ∀ l ∈ S, ‖P.freq l‖ ≤ s) :
    (∑ l ∈ S, ‖fcoeff P f l x‖ ^ 2) ≤ 2 * (s ^ 2 * squareMass d x + squareMass a x) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (add_le_add (low_parseval P d x S hs) (scalar_parseval a x j S)) (by norm_num))
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_le_sum fun l _ => by rw [hsplit]; exact split_sq _ _

theorem growth_of_split (A : BaseSystem P C) (h b g : VField n r P.F) (j : Fin r)
    (hsplit : ∀ l, ∀ᵐ x ∂volume.restrict P.base,
      fcoeff P (A.lift h).h l x = fcoeff P (A.lift b).h l x +
        UnitAddTorus.mFourierCoeff ((A.lift g).h x j) l)
    (S : Finset (Lattice r)) {s : ℝ} (hs : ∀ l ∈ S, ‖P.freq l‖ ≤ s) :
    (∑ l ∈ S, (A.lift h).mass l) ≤
      2 * (s ^ 2 * (P.k ^ (n+r) * (P.k^2 * ‖b‖^2)) +
        P.k ^ (n+r) * (P.k^2 * ‖g‖^2)) := by
  obtain ⟨ib,hb⟩ := P.mass_scale (A.represents b)
  obtain ⟨ig,hg⟩ := P.mass_scale (A.represents g)
  have hi := integrable_finsetSum S (fun l _ => ((A.lift h).fint l).integrable)
  have hj := ((ib.integrable.const_mul (s^2)).add ig.integrable).const_mul 2
  have hle := integral_mono_ae hi hj (by
    filter_upwards [ae_all_iff.mpr hsplit] with x hx
    exact combined_parseval P _ _ _ x j hx S hs)
  simp only [Pi.add_apply] at hle
  rw [integral_finsetSum S (fun l _ => ((A.lift h).fint l).integrable),
    integral_const_mul,integral_add (ib.integrable.const_mul (s^2)) ig.integrable,
    integral_const_mul] at hle
  unfold Field.mass
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left hle P.Qpos.le).trans ?_
  rw [mul_left_comm P.Q, mul_add P.Q, mul_left_comm P.Q]
  exact mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left hb (sq_nonneg _)) hg) (by norm_num)

theorem scale_bound (P : Drum n r) {B s : ℝ} (hs : 0 < s)
    {b g : VField n r P.F} (hb : ‖b‖^2 ≤ B / (P.k * s))
    (hg : ‖g‖^2 ≤ (P.k⁻¹)^2 * (P.k * s * B)) :
    2 * (s ^ 2 * (P.k ^ (n+r) * (P.k^2 * ‖b‖^2)) +
      P.k ^ (n+r) * (P.k^2 * ‖g‖^2)) ≤ s * (4 * (P.k ^ (n+r) * (P.k * B))) := by
  have hk := P.hk
  calc
    _ ≤ 2 * (s ^ 2 * (P.k ^ (n+r) * (P.k^2 * (B / (P.k * s)))) +
          P.k ^ (n+r) * (P.k^2 * ((P.k⁻¹)^2 * (P.k * s * B)))) := by gcongr
    _ = _ := by field_simp; ring

/-- The field and ball growth (5.4), in the normalization of the k-dilated drum.
One and the same field works at every radius. The constant 4 is absolute. -/
theorem interval_growth (A : BaseSystem P C)
    {U : Fin m → Set (X (n+r))} {v : Fin m → X (n+r)}
    (hu : pieces P.F U v) (hv : vertical n r v) :
    ∃ h : VField n r P.F, DivOne n r P.F h ∧
      ∀ (S : Finset (Lattice r)) (s : ℝ), 0 ≤ s → (∀ l ∈ S, ‖P.freq l‖ ≤ s) →
        (∑ l ∈ S, (A.lift h).mass l) ≤ s * (4 * (P.k ^ (n+r) * (P.k * chords U v))) := by
  refine ⟨_, full_div hu hv, ?_⟩
  intro S s hs hS
  rcases hs.eq_or_lt with he|he
  · rw [← he, zero_mul]
    exact (Finset.sum_eq_zero fun l hl =>
      (A.lift (restrictField P (full_mem hu))).mass_zero l
        (le_antisymm ((hS l hl).trans_eq he.symm) (norm_nonneg _))).le
  obtain ⟨D⟩ := cut_exists hu hv (mul_pos P.hk he)
  have hr := P.hr
  let j : Fin r := ⟨0, by omega⟩
  have hoff : ∀ z ∉ P.F, fullField U v z = 0 := fun _ hz => (vec_off hu _ hz).1
  exact (growth_of_split A _ _ _ j (D.split (full_mem hu) hoff A j) S hS).trans
    (scale_bound P he (D.rem_bound (full_mem hu) (Lines.split_field hu).2.1)
      (D.scalar_bound j))

private theorem sum_on_subset {ι : Type*} (p : ι → Prop) (f : ι → ℝ) (hf : ∀ a, 0 ≤ f a)
    (b : ℝ) (hb : ∀ S : Finset ι, (∀ a ∈ S, p a) → ∑ a ∈ S, f a ≤ b) :
    ∃ c : ℝ, HasSum (fun a : Subtype p => f a.val) c ∧ c ≤ b := by
  have hsum (S : Finset (Subtype p)) : (∑ a ∈ S, f a.val) ≤ b := by
    have he := hb (S.map (Function.Embedding.subtype p)) (by
      intro a ha
      obtain ⟨x,_,rfl⟩ := Finset.mem_map.mp ha
      exact x.property)
    rw [Finset.sum_map] at he
    exact he
  have hm : Summable (fun a : Subtype p => f a.val) :=
    summable_of_sum_le (fun a => hf a.val) hsum
  exact ⟨_,hm.hasSum,hm.tsum_le_of_sum_le hsum⟩

/-- Equation (5.4) as a sum over the whole closed lattice ball. At k = 1
the factor Q built into Field.mass is exactly the paper's R^r. -/
theorem fourier_ball (A : BaseSystem P C)
    {U : Fin m → Set (X (n+r))} {v : Fin m → X (n+r)}
    (hu : pieces P.F U v) (hv : vertical n r v) :
    ∃ h : VField n r P.F, DivOne n r P.F h ∧ ∀ s : ℝ, 0 ≤ s →
      ∃ b : ℝ, HasSum (fun l : {l : Lattice r // ‖P.freq l‖ ≤ s} =>
        (A.lift h).mass l.val) b ∧ b ≤ s * (4 * (P.k ^ (n+r) * (P.k * chords U v))) := by
  obtain ⟨h,hd,hb⟩ := interval_growth A hu hv
  refine ⟨h,hd,?_⟩
  intro s hs
  exact sum_on_subset (fun l => ‖P.freq l‖ ≤ s) (A.lift h).mass (A.lift h).mass_nn _
    (fun S => hb S s hs)

end Packing.FiberChord
