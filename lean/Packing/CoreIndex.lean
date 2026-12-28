-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Packing.StabilityResult

@[expose] public noncomputable section
open Set Filter Topology Module
namespace Packing.Stability

variable {d : ℕ} {Q : Modes d → ℝ} {A : Modes d → Prop} {b : ℝ}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The index is tested against all strictly negative finite-dimensional
spaces in the closure of the allowed core. The closure uses the given norm
of E, and the extension must be continuous in that norm. -/
def ClosureIndex (Q : Modes d → ℝ) (A : Modes d → Prop) (b : ℝ) : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (T : Modes d →ₗ[ℂ] E) (q : E → ℝ), Continuous q →
    (∀ (a : ℂ) x, q (a • x) = ‖a‖^2 * q x) →
    (∀ u, A u → q (T u) = Q u) →
    ∀ V : Submodule ℂ E, Module.Finite ℂ V →
      (∀ v ∈ V, v ∈ closure (T '' {u | A u})) →
      (∀ v ∈ V, v ≠ 0 → q v < 0) → (finrank ℂ V : ℝ) ≤ b

private theorem approximate_list {n : ℕ} {q : E → ℝ} (hc : Continuous q)
    {D : Set E} (x : Fin n → E) (hx : ∀ i, x i ∈ closure D)
    (hn : ∀ a : Fin n → ℂ, a ≠ 0 → q (∑ i, a i • x i) < 0) :
    ∃ y : Fin n → E, (∀ i, y i ∈ D) ∧
      ∀ a : Fin n → ℂ, ‖a‖ = 1 → q (∑ i, a i • y i) < 0 := by
  let O := {p : (Fin n → E) × (Fin n → ℂ) | q (∑ i, p.2 i • p.1 i) < 0}
  have ho : IsOpen O := isOpen_lt (hc.comp (show Continuous
      (fun p : (Fin n → E) × (Fin n → ℂ) => ∑ i, p.2 i • p.1 i) by fun_prop))
      continuous_const
  have hs : {x} ×ˢ Metric.sphere (0 : Fin n → ℂ) 1 ⊆ O := by
    rintro ⟨y,a⟩ ⟨hy,ha⟩
    change y = x at hy
    subst y
    exact hn a (by rintro rfl; simp at ha)
  obtain ⟨U,W,hU,_,h₁,h₂,h₃⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_sphere _ _) ho hs
  have he : x ∈ closure (Set.pi univ (fun _ => D)) := mem_closure_pi.mpr fun i _ => hx i
  obtain ⟨y,hy,hy'⟩ := mem_closure_iff.mp he U hU (h₁ (mem_singleton x))
  exact ⟨y,fun i => hy' i trivial,fun a ha => h₃ (a := (y,a)) ⟨hy,h₂ (by simpa using ha)⟩⟩

theorem IndexLE.closure (h : IndexLE Q A b) (hz : Q 0 = 0)
    (hs : ∀ (n : ℕ) (v : Fin n → Modes d), (∀ i, A (v i)) →
      ∀ a : Fin n → ℂ, A (∑ i, a i • v i)) : ClosureIndex Q A b := by
  classical
  intro E _ _ T q hc hq ht V hfin hclos hneg
  let n := finrank ℂ V
  let f := Module.finBasis ℂ V
  let x : Fin n → E := fun i => (f i).val
  have hn (a : Fin n → ℂ) (ha : a ≠ 0) : q (∑ i, a i • x i) < 0 := by
    have he : (∑ i, a i • x i) = V.subtype (∑ i, a i • f i) := by
      rw [map_sum]; simp only [map_smul]; rfl
    rw [he]
    apply hneg _ (Submodule.coe_mem _)
    intro hz'
    apply ha
    have hw : ∑ i, a i • f i = 0 := V.subtype_injective (by rwa [map_zero])
    exact funext (Fintype.linearIndependent_iff.mp f.linearIndependent a hw)
  obtain ⟨y,hy,hy'⟩ := approximate_list hc x (fun i => hclos _ (f i).property) hn
  choose v hv hv' using hy
  let L : (Fin n → ℂ) →ₗ[ℂ] Modes d := {
    toFun a := ∑ i, a i • v i
    map_add' := by intro a b; simp [add_smul,Finset.sum_add_distrib]
    map_smul' := by intro a b; simp [Finset.smul_sum,mul_smul] }
  have hL (a) : A (L a) := hs n v hv a
  have hlt (a : Fin n → ℂ) (ha : a ≠ 0) : Q (L a) < 0 := by
    have hp := norm_pos_iff.mpr ha
    let c : ℂ := ((‖a‖:ℂ))⁻¹
    have hs' : ‖c • a‖ = 1 := by
      simp [c,norm_smul,inv_mul_cancel₀ hp.ne']
    have hh := hy' _ hs'
    have hh' : T (L (c • a)) = ∑ i, (c • a) i • y i := by
      change T (∑ i, (c • a) i • v i) = _
      rw [map_sum]
      simp only [map_smul,hv']
    rw [← hh',map_smul,map_smul,hq,ht _ (hL a)] at hh
    exact neg_of_mul_neg_right hh (sq_nonneg _)
  have hi : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro a ha
    by_contra ha'
    have ht' := hlt a ha'
    rw [ha,hz] at ht'
    exact lt_irrefl _ ht'
  have rank := h (LinearMap.range L)
    ⟨inferInstance,by
      rintro _ ⟨a,rfl⟩ hv
      exact hlt a (by rintro rfl; simp at hv)⟩ (by rintro _ ⟨a,rfl⟩; exact hL a)
  rw [LinearMap.finrank_range_of_inj hi] at rank
  simpa only [Module.finrank_pi,Fintype.card_fin] using rank

/-- Lemma 3.2 on the form closure for every continuous extension with
the same quadratic scaling, including the trigonometric form completion. -/
theorem Soft.closure {κ : Cutoffs} {a : ℝ} (h : Soft d κ a) :
    ∀ l ε : ℝ, l ∈ Ioo (0 : ℝ) (1/8) → 0 < ε →
    ∀ᶠ R in atTop, ∀ f : X d → ℝ, Potential (cube d R) f 1 →
      ClosureIndex (fun u => freeForm R u + l * perturbation κ R f u) (fun x => x ∈ Set.univ)
        ((L d - a * l * average R f + ε) * R^d) := by
  intro l ε hl hε
  filter_upwards [h l ε hl hε] with R hR
  intro f hf
  exact (hR f hf).closure (by simp [freeForm,perturbation,poly,average]) (by intros; trivial)

/-- Lemma 3.3 on the closure of the retained modes, for every continuous
extension of the shifted form with the same quadratic scaling. -/
theorem Signed.closure {κ : Cutoffs} {a δ₀ : ℝ} (h : Signed d κ a δ₀) :
    ∀ M : ℝ, 0 < M → ∃ C : ℝ, 0 < C ∧
    ∀ l b δ ε : ℝ, l ∈ Ioo (0 : ℝ) (1/8) → b ∈ Ioo (0 : ℝ) (1/8) →
      δ ∈ Ioc (0 : ℝ) δ₀ → 0 < ε →
    ∀ᶠ R in atTop, ∀ f U : X d → ℝ, Potential (cube d R) f 1 → Potential (cube d R) U M →
      ClosureIndex (shiftedForm κ R l b δ f U) (retained R b)
        ((L d - a * l * average R f + C * average R U + ε) * R^d) := by
  intro M hM
  obtain ⟨C,hC,h⟩ := h M hM
  refine ⟨C,hC,?_⟩
  intro l b δ ε hl hb hδ hε
  filter_upwards [h l b δ ε hl hb hδ hε] with R hR
  intro f U hf hu
  apply (hR f U hf hu).closure (form_zero κ R l b δ f U).1
  intro n v hv a p hp
  by_contra hn
  have hz (i) : v i p = 0 := by
    by_contra hne
    exact hn (hv i p (Finsupp.mem_support_iff.mpr hne))
  exact (Finsupp.mem_support_iff.mp hp) (by simp [hz])

end Packing.Stability
