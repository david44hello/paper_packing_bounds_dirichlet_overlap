-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Synthesize the potential decomposition and the normalized vectors for one kernel element.
module
public import Packing.Core
public import Packing.LowerTrials.Assign

@[expose] public noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace Packing.LowerTrials
open Filler
variable {d n K J a : ℕ} {R t γ b A C : ℝ} {Z : Cell d}

variable {W : Density d A} {c : Fin n → Fin a → X d}
  {z : X d → X d} {H μ : ℝ} {I E : Finset (Lattice d)} {u w f : Coeff d}

/-- The only physical information used by the multiplier step. -/
structure Residual (R : ℝ) (I : Finset (Lattice d)) (u : Coeff d)
    (W : Density d A) (g : X d → ℂ) (M : ℝ) : Prop where
  mem : MemLp g 2
  potential : (∫ x, ‖W.apply g x‖ ^ 2) = M
  high : ∃ h : X d → ℂ, MemLp h 2 ∧ (∫ x, ‖h x‖ ^ 2) = ‖u - cut I u‖ ^ 2 ∧
    ∀ᵐ x ∂W.ν, g x = h x + synth R I u x

def measured (v : Filler.Vector R γ t E) (W : Density d A)
    (r s : X d → Coeff d) :=
  Integrable (fun x => ‖⟪v.w,r x⟫_ℂ‖ ^ 2 + ‖⟪v.w,s x⟫_ℂ‖ ^ 2) W.ν ∧
    v.state.error = ∫ x, (‖⟪v.w,r x⟫_ℂ‖ ^ 2 + ‖⟪v.w,s x⟫_ℂ‖ ^ 2) ∂W.ν

/-- Pointwise synthesis, with the high part carried by its actual physical representative. -/
theorem multiplier {g h l r : X d → ℂ} (W : Density d A) {s : ℝ} (hs : 0 < s)
    (hg : MemLp g 2) (hh : MemLp h 2) (hl : MemLp (W.apply l) 2 volume) (hr : MemLp (W.apply r) 2 volume)
    (he : ∀ᵐ x ∂W.ν, g x = h x + (Real.sqrt s : ℂ) * (l x + r x)) :
    ∃ main : Lp ℂ 2 (volume : Measure (X d)),
      s * ‖main‖ ^ 2 ≤ A * (∫ x, ‖h x‖ ^ 2) ∧
      s * ‖main + hl.toLp _ + hr.toLp _‖ ^ 2 = ∫ x, ‖W.apply g x‖ ^ 2 := by
  let T : ℂ := Real.sqrt s
  have ht : T ≠ 0 := by unfold T; positivity
  have norm (v : Lp ℂ 2 (volume : Measure (X d))) :
      ‖T • v‖ ^ 2 = s * ‖v‖ ^ 2 := by
    rw [norm_smul, mul_pow, show ‖T‖ ^ 2 = s by
      rw [show T = (Real.sqrt s : ℂ) from rfl, Complex.norm_real, Real.norm_eq_abs,
        sq_abs, Real.sq_sqrt hs.le]]
  let v := (W.mem hh).toLp _
  refine ⟨T⁻¹ • v, ?_, ?_⟩
  · rw [← norm, smul_inv_smul₀ ht, norm_toLp]
    exact W.bound_energy hh
  rw [← norm, smul_add, smul_add, smul_inv_smul₀ ht, ← norm_toLp (W.mem hg)]
  congr 2
  apply Lp.ext
  filter_upwards [Lp.coeFn_add (v + T • hl.toLp _) (T • hr.toLp _),
    Lp.coeFn_add v (T • hl.toLp _), Lp.coeFn_smul T (hl.toLp _), Lp.coeFn_smul T (hr.toLp _),
    hl.coeFn_toLp, hr.coeFn_toLp, (W.mem hg).coeFn_toLp, (W.mem hh).coeFn_toLp,
    W.ae.mp he] with x h1 h2 h3 h4 h5 h6 h7 h8 h9
  rw [h1, Pi.add_apply, h2, Pi.add_apply, h3, h4, Pi.smul_apply, Pi.smul_apply, h5,h6,h7]
  change v x + T * W.apply l x + T * W.apply r x = W.apply g x
  rw [show v x = W.apply h x from h8]
  by_cases hx : W.val x = 0
  · simp [Density.apply, hx]
  simp only [Density.apply, h9 hx, T]
  ring

structure Forms (R γ t : ℝ) (u f : Coeff d) (M : ℝ) : Prop where
  paired : ⟪f,u⟫_ℂ = ⟪f,f⟫_ℂ
  energy : ∃ ef eh : ℝ,
    HasSum (fun p => ‖frequency R p‖ ^ 2 * ‖f p‖ ^ 2) ef ∧
    HasSum (fun p => ‖frequency R p‖ ^ 2 * ‖(u-f) p‖ ^ 2) eh ∧
    HasSum (fun p => ‖frequency R p‖ ^ 2 * ‖u p‖ ^ 2) (ef+eh) ∧
    ef ≤ ‖f‖ ^ 2 + M ∧ eh ≤ cutoff γ t * ‖u-f‖ ^ 2

theorem state_exists (h : Assignment W c z H b)
    (hi : mid R t C I) (hA : 0 ≤ A) (hC : 64 * A ≤ C)
    (hg : 0 < γ) (ht : 0 < t) (ht' : t < 1 / 32)
    (hK : 1 ≤ K) (hk : H*b ≤ K) (hw : ‖w‖ = 1)
    (hu : Normalized R γ t u w μ) (hz : ∀ i j, Cancels R K I u (c i j))
    {M : ℝ} (hf : Forms R γ t u f M) {g : X d → ℂ} (hr : Residual R I u W g M)
    (E : Finset (Lattice d)) :
    ∃ v : Filler.Vector R γ t E, v.u = u ∧ v.f = f ∧ v.w = w ∧ v.μ = μ ∧
      measured v W (row1 R γ t I K z) (row2 R γ t I K z) := by
  let l := fun x => ⟪row1 R γ t I K z x,w⟫_ℂ
  let r := fun x => ⟪row2 R γ t I K z x,w⟫_ℂ
  obtain ⟨hl,hr'⟩ := h.integrable hi ht' γ hK hk hw
  have h1 : MemLp (W.apply l) 2 := W.mem_weighted
    (err_measurable h.meas (err := rad K) (fun _ => by unfold rad wave; fun_prop) w) hl
  have h2 : MemLp (W.apply r) 2 := W.mem_weighted
    (err_measurable h.meas (err := rem K) (fun _ => by unfold rem taylor wave; fun_prop) w) hr'
  obtain ⟨y,hy,hy',he⟩ := hr.high
  have hsplit : ∀ᵐ x ∂W.ν, g x = y x + (Real.sqrt (t*μ) : ℂ) * (l x + r x) := by
    filter_upwards [he,h.near] with x hx hx'
    obtain ⟨i,j,hij⟩ := hx'.1
    rw [hx, ← synth_identity hu hg ht ht' hi x (z x) (hij.symm ▸ hz i j)]
    rfl
  obtain ⟨main,hmain,hpot⟩ := multiplier W (mul_pos ht hu.pos) hr.mem hy h1 h2 hsplit
  rw [hy'] at hmain
  rw [hr.potential] at hpot
  let p := ‖main + h1.toLp _ + h2.toLp _‖
  have parts : PotentialParts u R t μ p ‖h1.toLp _‖ ‖h2.toLp _‖ := by
    refine ⟨A,hA,u-cut I u,?_,main,h1.toLp _,h2.toLp _,hmain,rfl,rfl,rfl⟩
    intro i hne
    have hb := high_cutoff hi hu.keep i hne
    exact ⟨hb.1,hC.trans hb.2⟩
  have form : Rayleigh u f R γ t μ p := by
    constructor
    rw [show t * μ * p ^ 2 = M from hpot]
    exact hf.energy
  let v : Filler.Vector R γ t E :=
    ⟨u,f,w,u-cut E u,cut E f,μ,p,‖h1.toLp _‖,‖h2.toLp _‖,hu.pos,hu.unit,hf.paired,
     hu.weighted hg ht,hu.keep,fun p => by by_cases hp : p ∈ E <;> simp [hp],
     cut_at _ _,form,parts⟩
  refine ⟨v,rfl,rfl,rfl,rfl,?_⟩
  have hl' : Integrable (fun x => ‖l x‖ ^ 2) W.ν := hl.norm.integrable_sq
  have hr'' : Integrable (fun x => ‖r x‖ ^ 2) W.ν := hr'.norm.integrable_sq
  unfold measured
  simp only [show v.w = w from rfl, norm_inner_symm (x := w)]
  refine ⟨hl'.add hr'', ?_⟩
  change ‖h1.toLp _‖ ^ 2 + ‖h2.toLp _‖ ^ 2 = ∫ x, (‖l x‖ ^ 2 + ‖r x‖ ^ 2) ∂W.ν
  rw [norm_toLp, norm_toLp, W.energy, W.energy, integral_add hl' hr'']

end Packing.LowerTrials
