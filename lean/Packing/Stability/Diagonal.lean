-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Section 3. Diagonal forms and square completion on the two finite blocks.
module
public import Packing.Stability.Schur

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal Asymptotics
namespace Packing.Stability
open Classical
variable {d : ℕ} {F S : Set (X d)} {M : ℝ} {U : X d → ℝ}

namespace Diagonal
variable {ι : Type} {n : ℕ}

def form (S : Finset ι) (w : ι → ℝ) (x : ι → ℂ) := ∑ i ∈ S, w i * ‖x i‖^2

def inverse (w : ι → ℝ) : (ι → ℂ) →ₗ[ℂ] (ι → ℂ) :=
  LinearMap.pi fun i => (w i)⁻¹ • LinearMap.proj i

theorem square (S : Finset ι) (w : ι → ℝ) (hw : ∀ i ∈ S, w i ≠ 0)
    (x y : ι → ℂ) :
    form S w (x + inverse w y) = form S w x +
      2 * (∑ i ∈ S, inner ℝ (x i) (y i)) + form S (fun i => (w i)⁻¹) y := by
  unfold form
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  have h := hw i hi
  change w i * ‖x i + (w i)⁻¹ • y i‖^2 = _
  rw [norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs]
  field_simp

/-- Injection of the negative coordinates of w, and projection onto exactly
those coordinates, when two diagonal forms have the same signs. -/
structure Split (S : Finset ι) (w w' : ι → ℝ) (m : ℕ) where
  put : Block m →ₗ[ℂ] (ι → ℂ)
  get : (ι → ℂ) →ₗ[ℂ] Block m
  neg : ∀ y, y ≠ 0 → form S w (put y) < 0
  pos : ∀ x, get x = 0 → 0 ≤ form S w' x

theorem Split.nonpos {m : ℕ} {S : Finset ι} {w w' : ι → ℝ} (s : Split S w w' m)
    (x : Block m) : form S w (s.put x) ≤ 0 := by
  by_cases h : x = 0
  · simp [h, form]
  · exact (s.neg x h).le

theorem split_exists (S : Finset ι) (w w' : ι → ℝ)
    (hs : ∀ i ∈ S, w' i < 0 → w i < 0) : ∃ m, Nonempty (Split S w w' m) := by
  let T := S.filter (fun i => w i < 0)
  let e := T.equivFin
  let put : Block T.card →ₗ[ℂ] (ι → ℂ) := LinearMap.pi fun i =>
    if h : i ∈ T then LinearMap.proj (e ⟨i,h⟩) else 0
  let get : (ι → ℂ) →ₗ[ℂ] Block T.card :=
    LinearMap.pi fun j => LinearMap.proj (e.symm j).val
  have hp (x : Block T.card) (i : ι) (hi : i ∈ T) : put x i = x (e ⟨i,hi⟩) := by
    simp [put, hi]
  have hg (x : ι → ℂ) (i : ι) (hi : i ∈ T) : get x (e ⟨i,hi⟩) = x i := by
    simp [get]
  refine ⟨T.card, ⟨⟨put,get,?_,?_⟩⟩⟩
  · intro x hx
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hx
    let i := e.symm j
    have hi : i.val ∈ S ∧ w i.val < 0 := Finset.mem_filter.mp i.property
    have hz : put x i.val ≠ 0 := by
      rw [hp x _ i.property]
      simpa [i] using hj
    apply Finset.sum_neg'
    · intro a _
      by_cases ha : a ∈ T
      · exact mul_nonpos_of_nonpos_of_nonneg (Finset.mem_filter.mp ha).2.le (sq_nonneg _)
      · simp [put, ha]
    · exact ⟨i.val,hi.1,mul_neg_of_neg_of_pos hi.2 (sq_pos_of_pos (norm_pos_iff.mpr hz))⟩
  · intro x hx
    refine Finset.sum_nonneg fun i hi => ?_
    by_cases h : w' i < 0
    · have ht : i ∈ T := Finset.mem_filter.mpr ⟨hi,hs i hi h⟩
      rw [← hg x _ ht,hx]
      simp
    · exact mul_nonneg (le_of_not_gt h) (sq_nonneg _)

def push (S : Finset ι) (Z : ι → Output n) : (ι → ℂ) →ₗ[ℂ] Output n :=
  ∑ i ∈ S, (LinearMap.proj i).smulRight (Z i)

def pull (Z : ι → Output n) : Output n →ₗ[ℂ] (ι → ℂ) :=
  LinearMap.pi fun i => innerₛₗ ℂ (Z i)

def coord (n : ℕ) : Output n ≃ₗ[ℂ] Block n := WithLp.linearEquiv 2 ℂ _

theorem cross (S : Finset ι) (Z : ι → Output n) (x : ι → ℂ) (u : Output n) :
    (∑ i ∈ S, inner ℝ (x i) (pull Z u i)) =
      ∑ j, inner ℝ ((coord n) u j) (coord n (push S Z x) j) := by
  have he : RCLike.re (inner ℂ (push S Z x) u) = ∑ i ∈ S, inner ℝ (x i) (pull Z u i) := by
    simp only [push, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply,
      sum_inner, pull, LinearMap.pi_apply, innerₛₗ_apply_apply, real_inner_eq_re_inner ℂ,
      inner_smul_left, RCLike.inner_apply', map_sum]
  rw [← he, PiLp.inner_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_comm]
  exact (real_inner_eq_re_inner ℂ _ _).symm

def primal (S : Finset ι) (Z : ι → Output n) (D : ι → ℝ) (J : Fin n → ℝ) (x : ι → ℂ) :=
  form S D x - form Finset.univ (fun i => (J i)⁻¹) (coord n (push S Z x))

def dual (S : Finset ι) (Z : ι → Output n) (D : ι → ℝ) (J : Fin n → ℝ) (u : Output n) :=
  form Finset.univ J (coord n u) - form S (fun i => (D i)⁻¹) (pull Z u)

theorem balance {S : Finset ι} (Z : ι → Output n) {D : ι → ℝ} {J : Fin n → ℝ}
    (hD : ∀ i ∈ S, D i ≠ 0) (hJ : ∀ i, J i ≠ 0) (x : ι → ℂ) (u : Output n) :
    form S D (x + inverse D (pull Z u)) + dual S Z D J u =
    primal S Z D J x +
      form Finset.univ J (coord n u + inverse J (coord n (push S Z x))) := by
  rw [square S D hD, square Finset.univ J (fun i _ => hJ i), cross]
  unfold dual primal
  ring


theorem completions {V : Submodule ℂ (Modes d)} {Q Q' : Modes d → ℝ}
    {S : Finset ι} {Z : ι → Output n} {D D' : ι → ℝ} {J J' : Fin n → ℝ}
    (hD : ∀ i ∈ S, D i ≠ 0) (hD' : ∀ i ∈ S, D' i ≠ 0)
    (hJ : ∀ i, J i ≠ 0) (hJ' : ∀ i, J' i ≠ 0)
    (hnegD : ∀ i ∈ S, D i < 0 → D' i < 0) (hnegJ : ∀ i, J' i < 0 → J i < 0)
    (read : V →ₗ[ℂ] (ι → ℂ)) (write : (ι → ℂ) →ₗ[ℂ] Modes d)
    (hq : ∀ x : V, Q x = primal S Z D J (read x))
    (hq' : ∀ x, Q' (write x) = primal S Z D' J' x) :
    ∃ j m : ℕ, ∃ p : Completions V Q Q' j m n,
      p.F = dual S Z D J ∧ p.G = dual S Z D' J' := by
  obtain ⟨m,⟨a⟩⟩ := split_exists S D' D hnegD
  obtain ⟨j,⟨b⟩⟩ := split_exists Finset.univ J J' (fun i _ => hnegJ i)
  let R := read.comp (LinearMap.fst ℂ (↥V) (Block j))
  let Y := b.put.comp (LinearMap.snd ℂ (↥V) (Block j))
  let U := (coord n).symm.toLinearMap.comp
    (Y - (inverse J).comp ((coord n).toLinearMap.comp ((push S Z).comp R)))
  let P := a.get.comp (R + (inverse D).comp ((pull Z).comp U))
  let W := a.put.comp (LinearMap.fst ℂ (Block m) (Output n))
  let T := LinearMap.snd ℂ (Block m) (Output n)
  let X := W - (inverse D').comp ((pull Z).comp T)
  let H := b.get.comp (((coord n).toLinearMap.comp T) +
    (inverse J').comp ((coord n).toLinearMap.comp ((push S Z).comp X)))
  refine ⟨j,m,⟨P.prod U, (write.comp X).prod H, dual S Z D J, dual S Z D' J', ?_, ?_⟩,rfl,rfl⟩
  · intro x y hy
    change a.get (read x + inverse D (pull Z (U (x,y)))) = 0 at hy
    change dual S Z D J (U (x,y)) ≤ Q x ∧ (y ≠ 0 → dual S Z D J (U (x,y)) < Q x)
    have he : coord n (U (x,y)) + inverse J (coord n (push S Z (read x))) = b.put y := by
      change coord n ((coord n).symm (b.put y - inverse J (coord n (push S Z (read x))))) + _ = _
      rw [LinearEquiv.apply_symm_apply, sub_add_cancel]
    have h := balance Z hD hJ (read x) (U (x,y))
    rw [he, ← hq] at h
    have hpos := a.pos _ hy
    exact ⟨by linarith only [h,hpos,b.nonpos y], fun hn => by linarith only [h,hpos,b.neg y hn]⟩
  · intro w u hw
    change b.get (coord n u + inverse J' (coord n (push S Z (X (w,u))))) = 0 at hw
    change Q' (write (X (w,u))) ≤ dual S Z D' J' u ∧
      (w ≠ 0 → Q' (write (X (w,u))) < dual S Z D' J' u)
    have he : X (w,u) + inverse D' (pull Z u) = a.put w := sub_add_cancel _ _
    have h := balance Z hD' hJ' (X (w,u)) u
    rw [he, ← hq'] at h
    have hpos := b.pos _ hw
    exact ⟨by linarith only [h,hpos,a.nonpos w], fun hn => by linarith only [h,hpos,a.neg w hn]⟩

end Diagonal

end Packing.Stability
