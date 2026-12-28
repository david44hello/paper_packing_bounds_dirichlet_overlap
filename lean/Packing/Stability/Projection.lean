-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Section 3. Projection and trace arguments for strict indices.
module
public import Packing.Stability.Torus

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal Asymptotics
namespace Packing.Stability
open Classical
variable {d : ℕ} {F S : Set (X d)} {M : ℝ} {U : X d → ℝ}

variable {E H : Type} [AddCommGroup E] [Module ℂ E] [Module.Finite ℂ E]
  [AddCommGroup H] [Module ℂ H] [Module.Finite ℂ H]

/-- After imposing linear constraints, a strictly negative image has lost at
most the dimension of the constraint space. No surjectivity is needed. -/
theorem remove_constraints {Q : Modes d → ℝ} {B : ℝ} (hz : Q 0 = 0)
    {A : Modes d → Prop} (hi : IndexLE Q A B)
    (cut : E →ₗ[ℂ] H) (out : E →ₗ[ℂ] Modes d)
    (ha : ∀ x, cut x = 0 → A (out x))
    (hneg : ∀ x, cut x = 0 → x ≠ 0 → Q (out x) < 0) :
    (Module.finrank ℂ E : ℝ) ≤ B + Module.finrank ℂ H := by
  let g := out.domRestrict (LinearMap.ker cut)
  have hle (x : LinearMap.ker cut) (hx : x ≠ 0) : Q (g x) < 0 :=
    hneg x x.property (fun he => hx (Subtype.ext he))
  have hinj : Function.Injective g := by
    apply (injective_iff_map_eq_zero g).mpr
    intro x hx
    by_contra hn
    have := hle x hn
    rw [hx, hz] at this
    exact lt_irrefl _ this
  have hn : Negative Q (LinearMap.range g) := by
    refine ⟨inferInstance, ?_⟩
    rintro _ ⟨x,rfl⟩ hx
    exact hle x (fun he => hx (by simp [he]))
  have hu := hi _ hn (by rintro _ ⟨x,rfl⟩; exact ha x x.property)
  rw [LinearMap.finrank_range_of_inj hinj] at hu
  have hd := cut.finrank_range_add_finrank_ker
  have hr := (LinearMap.range cut).finrank_le
  rw [← hd, Nat.cast_add, add_comm]
  exact add_le_add hu (Nat.cast_le.mpr hr)

section Trace
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

private theorem cons_orthonormal {s : ℕ} {v : Fin s → W} {x : W}
    (hv : Orthonormal ℂ v) (hx : ‖x‖ = 1) (h : ∀ i, inner ℂ (v i) x = 0) :
    Orthonormal ℂ (Fin.cons x v : Fin (s+1) → W) := by
  constructor
  · intro i
    cases i using Fin.cases with
    | zero => simpa using hx
    | succ i => simpa using hv.1 i
  · intro i j hij
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact (hij rfl).elim
    · simpa using (inner_eq_zero_symm (𝕜 := ℂ)).mp (h _)
    · simpa using h _
    · simpa using hv.2 (Fin.succ_injective _ |>.ne_iff.mp hij)

/-- A trace budget on orthonormal systems removes all bad directions by a
single linear map. The good inequality can be non-strict at the threshold. -/
theorem trace_cut {B : ℝ} (bad : W → Prop)
    (hnorm : ∀ x, bad x → ∃ a : ℂ, ‖a • x‖ = 1 ∧ bad (a • x))
    (budget : ∀ s : ℕ, ∀ v : Fin s → W, Orthonormal ℂ v → (∀ i, bad (v i)) → (s : ℝ) ≤ B) :
    ∃ s : ℕ, (s : ℝ) ≤ B ∧ ∃ cut : W →ₗ[ℂ] Block s, ∀ x, cut x = 0 → ¬ bad x := by
  let S : Set ℕ := {s | ∃ v : Fin s → W, Orthonormal ℂ v ∧ ∀ i, bad (v i)}
  have hne : S.Nonempty := ⟨0, Fin.elim0, ⟨fun i => i.elim0, fun i => i.elim0⟩, fun i => i.elim0⟩
  obtain ⟨n,hn⟩ := exists_nat_gt B
  have hf : S.Finite := by
    refine (finite_Iio n).subset ?_
    rintro s ⟨v,hv,hbad⟩
    exact Nat.cast_lt.mp ((budget s v hv hbad).trans_lt hn)
  obtain ⟨s,⟨v,hv,hbad⟩,hmax⟩ := hf.exists_maximalFor id _ hne
  refine ⟨s,budget s v hv hbad,LinearMap.pi (fun i => innerₛₗ ℂ (v i)),?_⟩
  intro x hx hb
  obtain ⟨a,ha,hax⟩ := hnorm x hb
  have h : ∀ i, inner ℂ (v i) (a • x) = 0 := by
    intro i
    have he : inner ℂ (v i) x = 0 := congrFun hx i
    rw [inner_smul_right, he, mul_zero]
  have hs : s+1 ∈ S := by
    refine ⟨_, cons_orthonormal hv ha h, ?_⟩
    intro i
    cases i using Fin.cases with
    | zero => simpa using hax
    | succ i => simpa using hbad i
  exact Nat.not_succ_le_self s (hmax hs (Nat.le_succ s))

theorem trace_threshold {B τ : ℝ} (hτ : 0 < τ) (q : W → ℝ)
    (scale : ∀ a : ℂ, ∀ x, q (a • x) = ‖a‖ ^ 2 * q x)
    (budget : ∀ s : ℕ, ∀ v : Fin s → W, Orthonormal ℂ v → (∑ i, q (v i)) ≤ B) :
    ∃ s : ℕ, (s : ℝ) * τ ≤ B ∧ ∃ cut : W →ₗ[ℂ] Block s,
      ∀ x, cut x = 0 → q x ≤ τ * ‖x‖ ^ 2 := by
  have hzero : q 0 = 0 := by simpa using scale 0 0
  let bad := fun x => τ * ‖x‖ ^ 2 < q x
  have hnorm : ∀ x, bad x → ∃ a : ℂ, ‖a • x‖ = 1 ∧ bad (a • x) := by
    intro x hx
    have hn : x ≠ 0 := by
      intro he
      simp [bad, he, hzero] at hx
    have hp := norm_pos_iff.mpr hn
    let a := ((‖x‖ : ℂ)⁻¹)
    have ha : ‖a‖ = ‖x‖⁻¹ := by simp [a]
    refine ⟨a, by rw [norm_smul, ha, inv_mul_cancel₀ hp.ne'], ?_⟩
    unfold bad at *
    rw [norm_smul, scale, mul_pow, mul_left_comm]
    exact mul_lt_mul_of_pos_left hx (by rw [ha]; positivity)
  have hbud (s : ℕ) (v : Fin s → W) (hv : Orthonormal ℂ v) (hbad : ∀ i, bad (v i)) :
      (s : ℝ) ≤ B / τ := by
    refine (le_div_iff₀ hτ).mpr (le_trans ?_ (budget s v hv))
    have hle (i : Fin s) : τ ≤ q (v i) := by simpa [hv.1 i] using (hbad i).le
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hle i)
  obtain ⟨s,hs,cut,hcut⟩ := trace_cut bad hnorm hbud
  exact ⟨s,(le_div_iff₀ hτ).mp hs,cut,fun x hx => le_of_not_gt (hcut x hx)⟩

end Trace

end Packing.Stability
