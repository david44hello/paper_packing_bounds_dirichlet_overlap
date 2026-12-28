-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Pass finite variational trial spaces to the inclusive threshold on one period cube.
module
public import Packing.Core
public import Packing.LowerTrials.Compact
public import Packing.LowerTrials.Assemble

@[expose] public noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace Packing.LowerTrials
open Filler
variable {d n K J a : ℕ} {R t γ b A C : ℝ} {Z : Cell d}

open Filter Topology
variable {W : Density d A} {S : Submodule ℂ (Coeff d)} {E : ℝ}

def combination (v : Fin n → Coeff d) : (Fin n → ℂ) →ₗ[ℂ] Coeff d where
  toFun y := ∑ j, y j • v j
  map_add' x y := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.smul_sum,mul_smul]

theorem col {v : (Fin n → ℂ) →ₗ[ℂ] Coeff d} (x : Fin n → ℂ) :
    combination (fun j => v (Pi.single j 1)) x = v x := by
  change ∑ j, x j • v (Pi.single j 1) = v x
  rw [← show v (∑ j, x j • Pi.single j (1:ℂ)) = _ from
    (show v (∑ j, x j • Pi.single j (1:ℂ)) = ∑ j, x j • v (Pi.single j 1) by
      simp only [map_sum, map_smul])]
  congr 1
  ext i
  simp [Finset.sum_apply,Pi.single_apply]

def Almost (S : Submodule ℂ (Coeff d)) (W : Density d A) (hR : 0 < R) (E : ℝ) (n : ℕ) :=
  ∀ ε : ℝ, 0 < ε → ∃ T : (Fin n → ℂ) →ₗ[ℂ] Coeff d,
    ∀ y, T y ∈ S ∧ ‖down R (T y)‖ ^ 2 = ∑ i, ‖y i‖ ^ 2 ∧
      ‖T y‖ ^ 2 ≤ (1+E+ε) * ‖down R (T y)‖ ^ 2 + cost W hR (down R (T y))

theorem exact_limit (hR : 0 < R) (h : Almost S W hR E n)
    {U : Set (X d)} (hS : ∀ v ∈ S, Test R U v) :
    ∃ T : (Fin n → ℂ) →ₗ[ℂ] Coeff d, Function.Injective T ∧
      ∀ y, Dirichlet R U (T y) ∧ ∃ e, kinetic R (T y) e ∧
        e ≤ E * ‖T y‖ ^ 2 + cost W hR (T y) := by
  let δ := fun k : ℕ => 1 / ((k:ℝ) + 1)
  have hδ : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose T ht using fun k => h (δ k) (by unfold δ; positivity)
  let B := fun k j => T k (Pi.single j 1)
  have bh (k : ℕ) (y) : ‖T k y‖ ^ 2 ≤ (2+E+A) * ∑ i, ‖y i‖ ^ 2 := by
    have he := (ht k y).2.1
    have hb := cost_le W hR (down R (T k y))
    have hp := (ht k y).2.2
    rw [he] at hp hb
    have hk : δ k ≤ 1 := by unfold δ; rw [div_le_iff₀ (by positivity)]; simp
    linarith only [hp,hb,mul_le_mul_of_nonneg_right hk
      (show 0 ≤ ∑ i, ‖y i‖ ^ 2 from Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  have hc (k j) : ‖B k j‖ ≤ Real.sqrt (2+E+A) := by
    apply Real.le_sqrt_of_sq_le
    simpa [B, Pi.single_apply,apply_ite (fun x : ℂ => ‖x‖),ite_pow] using bh k (Pi.single j 1)
  obtain ⟨v,φ,hφ,hv⟩ := extract B hc
  let L := combination v
  have point (y) : Point (fun k => T (φ k) y) (L y) := by
    intro p
    have he (k) : T (φ k) y = combination (B (φ k)) y := (col _).symm
    simp_rw [he]
    simp only [L, combination,LinearMap.coe_mk,AddHom.coe_mk,FunLike.coe_sum,
      Finset.sum_apply,FunLike.coe_smul,Pi.smul_apply]
    apply tendsto_finsetSum
    intro j _
    exact tendsto_const_nhds.mul (hv j p)
  have bounded (y) (k : ℕ) :
      ‖T (φ k) y‖ ≤ Real.sqrt ((2+E+A) * ∑ i, ‖y i‖ ^ 2) :=
    Real.le_sqrt_of_sq_le (bh _ _)
  have strong (y) := (point y).strong hR (bounded y)
  have hn (y) : ‖down R (L y)‖ ^ 2 = ∑ i, ‖y i‖ ^ 2 := by
    apply tendsto_nhds_unique ((strong y).norm.pow 2)
    apply tendsto_const_nhds.congr'
    exact Eventually.of_forall fun k => (ht (φ k) y).2.1.symm
  refine ⟨(down R).comp L, (injective_iff_map_eq_zero _).mpr ?_, fun y => ?_⟩
  · intro y hy
    change down R (L y) = 0 at hy
    have hz := hn y
    rw [hy,norm_zero] at hz
    funext i
    have hi := Finset.single_le_sum (f := fun i => ‖y i‖ ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ i)
    exact norm_eq_zero.mp (by nlinarith)
  have hm := (point y).closed (bounded y) (fun k => (ht (φ k) y).1)
  have hc' : L y ∈ closure {u | Test R U u} :=
    closure_mono (s := (S : Set (Coeff d))) (fun _ hu => hS _ hu) hm
  refine ⟨limit_dirichlet hc',_,graph_energy R (L y),?_⟩
  have hr := ((cost_continuous W hR).tendsto _).comp (strong y)
  have hlim := ((tendsto_const_nhds (x := 1+E)).add
    (hδ.comp hφ.tendsto_atTop)).mul ((strong y).norm.pow 2)
  have hh := lower_norm (point y) (fun k => (ht (φ k) y).2.2) (hlim.add hr)
  change ‖L y‖ ^ 2 - ‖down R (L y)‖ ^ 2 ≤ E * ‖down R (L y)‖ ^ 2 + cost W hR (down R (L y))
  linarith

end Packing.LowerTrials
