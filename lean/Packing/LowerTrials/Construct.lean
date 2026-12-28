-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Construct every entry of the shared torus record from the uncut trial space.
module
public import Packing.Core
public import Packing.LowerTrials.Parts
public import Packing.Stability.Counts

@[expose] public noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace Packing.LowerTrials
open Filler
variable {d n K J a : ℕ} {R t γ b A C : ℝ} {Z : Cell d}

open Module
variable {P : Places Z R n} {W : Density d A} {H : ℝ}

def totalCount (Z : Cell d) (γ t : ℝ) :=
  Stability.potentialCount Z.U 1 Z.W + Packing.N Z.G (cutoff γ t)

/-- Data *before* imposing the free or moment constraints. -/
structure Direct (P : Places Z R n) (W : Density d A) (γ t : ℝ) where
  size : ℕ
  count : (size : ℝ) = n * totalCount Z γ t
  u : (Fin size → ℂ) →ₗ[ℂ] Coeff d
  inj : Function.Injective u
  data : ∀ y, ∃ (f : Coeff d) (g : X d → ℂ) (M : ℝ),
    Dirichlet R (P.set Z.U) f ∧ Dirichlet R (P.set Z.G) (u y - f) ∧
    Forms R γ t (u y) f M ∧ ∀ I, Residual R I (u y) W g M

theorem construct (hd : 1 ≤ d) (hR : 0 < R) (hn : 0 < n) (hscale : R^d = n * vol Z.Q)
    (hA : 0 ≤ A) (hC : 64*A ≤ C) (hc : 1 ≤ C)
    (hg : 0 < γ) (ht : 0 < t) (ht' : t < 1/32) (hK : 1 ≤ K)
    (hk : H * width d K ≤ K) (hm : (∫ x, W.val x) = n * Z.mass)
    {c : Fin n → Fin Z.boxes → X d} {z : X d → X d}
    (ha : Assignment W c z H (width d K))
    (V : Submodule ℂ (Sphere.S (d-1) → ℂ)) [Module.Finite ℂ V]
    (hp : ∀ (a : ℂ) (v : Fin (d-1) → ℂ), (fun x => taylor K (Sphere.linear a v x)) ∈ V)
    (D : Direct P W γ t) :
    ∃ T : Filler.Torus Stability.potentialCount Z K (finrank ℂ V) C H γ t, T.period = R := by
  obtain ⟨F,I,E,hF,hI,hE⟩ := windows d hR hg t C
  have hi : mid R t C I := hI
  obtain ⟨θ,hθ⟩ := lift_directions hd _ (hi.nonzero ht') V hp
  let L := remove R F I θ V c D.u
  let Y := LinearMap.ker L.map
  let U := D.u.comp (show (↥Y) →ₗ[ℂ] (Fin D.size → ℂ) from Y.subtype)
  have hu : Function.Injective U := D.inj.comp Y.subtype_injective
  have ene (y : Y) : FiniteEnergy R (U y) := by
    obtain ⟨f,g,M,_,_,hf,_⟩ := D.data y.val
    obtain ⟨ef,eh,_,_,he,_⟩ := hf.energy
    exact he.summable
  have ret (y : Y) : retained R t (U y) :=
    free_zero (R := R) (F := F) (I := I) (θ := θ) (c := c) (U := D.u) (V := V)
      (y := y.val) y.property hF
  obtain ⟨x,w,how,hx⟩ := weighted_basis hg ht U hu ene ret
  have hv (j : Fin (finrank ℂ (↥Y))) :
      ∃ v : Filler.Vector R γ t E, v.w = w j ∧ Dirichlet R (P.set Z.U) v.f ∧
        Dirichlet R (P.set Z.G) (v.u-v.f) ∧
        (∀ p, (Real.sqrt v.μ : ℂ) * (rootWeight R γ t p : ℂ) * v.w p = v.u p) ∧
        measured v W (row1 R γ t I K z) (row2 R γ t I K z) := by
    obtain ⟨y,μ,hy⟩ := normalize ht U ret (how.norm_eq_one j) (hx j)
    obtain ⟨f,g,M,hf,hh,hform,hg'⟩ := D.data y.val
    have hcan (i k) : Cancels R K I (U y) (c i k) :=
      taylor_zero (R := R) (F := F) (I := I) (θ := θ) (c := c) (U := D.u) (V := V)
        (y := y.val) y.property hθ i k
    obtain ⟨v,hvu,hvf,hvw,hvμ,herr⟩ :=
      state_exists ha hi hA hC hg ht ht' hK hk (how.norm_eq_one j) hy hcan hform (hg' I) E
    refine ⟨v,hvw,hvf.symm ▸ hf,?_,?_,herr⟩
    · rw [hvu,hvf]
      exact hh
    · rw [hvμ,hvw,hvu]
      exact hy.phase hg ht
  choose v hv using hv
  have ortho : Orthonormal ℂ (fun j => (v j).w) := by
    rw [show (fun j => (v j).w) = w from funext fun j => (hv j).1]
    exact how
  have errors : ErrorRows v (band R γ t I) K H (width d K) (n * Z.mass) :=
    ⟨W.ν, W.finite, W.total.trans hm, row1 R γ t I K z, row2 R γ t I K z,
      fun j => (hv j).2.2.2.2.1, fun j => (hv j).2.2.2.2.2, ha.localPhase hi ht' γ K⟩
  have comps : Components v P :=
    ⟨fun j => (hv j).2.1, fun j => (hv j).2.2.1, fun j => (hv j).2.2.2.1⟩
  exact ⟨⟨n,hn,R,hR,hscale,L,D.count,index F,index_inj F,fun i => (hF _).mp (index_mem F i),
    E,hE,v,ortho,band R γ t I,sample hR hg ht hc hi,errors,P,comps⟩, rfl⟩

end Packing.LowerTrials
