-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Section 3. Comparison of the two signed indices.
module
public import Packing.Stability.Projection

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal Asymptotics
namespace Packing.Stability
open Classical
variable {d : ℕ} {F S : Set (X d)} {M : ℝ} {U : X d → ℝ}

abbrev Output (n : ℕ) := EuclideanSpace ℂ (Fin n)

theorem weight_bounds (d : ℕ) {b s : ℝ} (hb : b ∈ Ioo (0 : ℝ) (1/8)) (hs : b ≤ s) :
    weight d b s ∈ Ioc (0 : ℝ) s := by
  have hb0 := hb.1
  have hs0 := hb0.trans_le hs
  have hl := logFactor_ge (show b ∈ Ioc (0 : ℝ) 1 from ⟨hb.1, by linarith [hb.2]⟩)
  have hl' := zero_lt_one.trans_le hl
  unfold weight
  split
  · exact ⟨hs0, le_rfl⟩
  split
  · have h1 := Real.rpow_le_one (div_nonneg hb0.le hs0.le) ((div_le_one hs0).mpr hs)
      (show (0:ℝ) ≤ 1/8 by norm_num)
    have h2 := (one_div_le_one_div_of_le one_pos hl).trans_eq (one_div (1:ℝ))
    exact ⟨by positivity, by nlinarith⟩
  · exact ⟨by positivity, div_le_self hs0.le hl⟩

/-- The scalar inequality for both sides of the unit sphere. -/
theorem resolvent_difference {x m δ : ℝ} (hm : m ∈ Ioc (0 : ℝ) |x|)
    (hδ : δ ∈ Ioc (0 : ℝ) (1/2)) :
    (x - δ*m)⁻¹ - x⁻¹ ∈ Icc (0 : ℝ) (2*δ*m / |x|^2) := by
  have hm0 := hm.1
  have hm1 := hm.2
  have hd := hδ.1
  have h1 : δ*m ≤ |x|/2 := by nlinarith [hδ.2]
  have h2 : |δ*m*x| ≤ |x|/2 * |x| := by
    rw [abs_mul, abs_of_pos (mul_pos hd hm0)]
    exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
  have h3 : |x|^2 / 2 ≤ (x - δ*m)*x := by
    nlinarith [le_abs_self (δ*m*x), sq_abs x]
  have hx : 0 < |x| := hm0.trans_le hm1
  have hp : 0 < (x - δ*m)*x := lt_of_lt_of_le (by positivity) h3
  have hne := (mul_ne_zero_iff.mp hp.ne')
  rw [show (x - δ*m)⁻¹ - x⁻¹ = δ*m / ((x - δ*m)*x) by
    have := hne.1
    have := hne.2
    field_simp
    ring]
  exact ⟨div_nonneg (by positivity) hp.le, by
    apply (div_le_div_iff₀ hp (by positivity : 0 < |x|^2)).mpr
    linarith only [mul_le_mul_of_nonneg_left h3 (mul_pos hd hm0).le]⟩

/-- Two changes of variables for the block forms. The first sends shifted negative
input and J-negative variables to D-shift negative coordinates and output. The
second sends D-negative coordinates and output to input and J'-negative coordinates.
The omitted coordinates in each completion have nonnegative form. -/
structure Completions (V : Submodule ℂ (Modes d)) (Q Q' : Modes d → ℝ)
    (j m n : ℕ) where
  first : (V × Block j) →ₗ[ℂ] (Block m × Output n)
  second : (Block m × Output n) →ₗ[ℂ] (Modes d × Block j)
  F : Output n → ℝ
  G : Output n → ℝ
  left : ∀ x y, (first (x,y)).1 = 0 →
    F (first (x,y)).2 ≤ Q x ∧ (y ≠ 0 → F (first (x,y)).2 < Q x)
  right : ∀ w u, (second (w,u)).2 = 0 →
    Q' (second (w,u)).1 ≤ G u ∧ (w ≠ 0 → Q' (second (w,u)).1 < G u)

private theorem block_rank (E : Type) [AddCommGroup E] [Module ℂ E] [Module.Finite ℂ E]
    (j m : ℕ) :
    Module.finrank ℂ ((E × Block j) × Block m) = Module.finrank ℂ E + j + m := by
  rw [Module.finrank_prod, Module.finrank_prod]
  simp [Block]

theorem compare_indices {V : Submodule ℂ (Modes d)} {j m n : ℕ} {Q Q' : Modes d → ℝ}
    (p : Completions V Q Q' j m n) (hv : Negative Q V) (hz : Q 0 = 0) (hz' : Q' 0 = 0)
    {L B : ℝ} (hi : IndexLE Q' (fun x => x ∈ Set.univ) L)
    (q : Output n → ℝ)
    (gap : ∀ u, p.G u ≤ p.F u - ‖u‖^2 / 4 + q u)
    (scale : ∀ a : ℂ, ∀ u, q (a • u) = ‖a‖ ^ 2 * q u)
    (trace : ∀ s : ℕ, ∀ v : Fin s → Output n, Orthonormal ℂ v → (∑ i, q (v i)) ≤ B) :
    (Module.finrank ℂ V : ℝ) ≤ L + 4 * B := by
  let inst := hv.1
  obtain ⟨s,hs,cut,hcut⟩ := trace_threshold (by norm_num : (0:ℝ) < 1/4) q scale trace
  let T := (V × Block j) × Block m
  let a : T →ₗ[ℂ] Block m × Output n := p.first.comp (LinearMap.fst ℂ _ _)
  let b : T →ₗ[ℂ] Modes d × Block j := p.second.comp
    ((LinearMap.snd ℂ _ _).prod ((LinearMap.snd ℂ _ _).comp a))
  let K : T →ₗ[ℂ] Block m × Block j × Block s := ((LinearMap.fst ℂ _ _).comp a).prod
    (((LinearMap.snd ℂ _ _).comp b).prod (cut.comp ((LinearMap.snd ℂ _ _).comp a)))
  let P : T →ₗ[ℂ] Modes d := (LinearMap.fst ℂ _ _).comp b
  have hn : ∀ t, K t = 0 → t ≠ 0 → Q' (P t) < 0 := by
    rintro ⟨⟨x,y⟩,w⟩ hk hne
    have h₁ : (p.first (x,y)).1 = 0 := congrArg Prod.fst hk
    have h₂ : (p.second (w,(p.first (x,y)).2)).2 = 0 := congrArg (fun t => t.2.1) hk
    have h₃ : cut (p.first (x,y)).2 = 0 := congrArg (fun t => t.2.2) hk
    have hle : p.G (p.first (x,y)).2 ≤ p.F (p.first (x,y)).2 := by
      linarith only [gap (p.first (x,y)).2, hcut _ h₃]
    obtain ⟨hl,hl'⟩ := p.left x y h₁
    obtain ⟨hr,hr'⟩ := p.right _ _ h₂
    by_cases hx : x = 0
    · have he : Q x = 0 := by rw [hx, Submodule.coe_zero, hz]
      by_cases hy : y = 0
      · have hw : w ≠ 0 := by intro h; exact hne (by rw [hx,hy,h]; rfl)
        exact (hr' hw).trans_le (hle.trans (hl.trans_eq he))
      · exact (hr.trans hle).trans_lt ((hl' hy).trans_eq he)
    · exact (hr.trans (hle.trans hl)).trans_lt
        (hv.2 x x.property (fun he => hx (Subtype.ext he)))
  have hu := remove_constraints (E := T) (H := Block m × Block j × Block s)
    hz' hi K P (fun _ _ => Set.mem_univ _) hn
  have he : Module.finrank ℂ T = Module.finrank ℂ V + j + m := block_rank V j m
  rw [he] at hu
  simp [Block, Module.finrank_prod] at hu
  linarith

end Packing.Stability
