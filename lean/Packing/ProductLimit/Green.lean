-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Obtain the distributional eigenvalue equation and expand the Dirichlet energy on smooth tests.
module
public import Packing.Core
public import Packing.Base
public import HeatDomain.Library
public import TauCeti.Analysis.PDE.WeakLaplacian
public import TauCeti.Analysis.InnerProductSpace.L2.Product

@[expose] public noncomputable section
open MeasureTheory Bornology Filter Set Topology
open scoped RealInnerProductSpace ContDiff
open InnerProductSpace Laplacian
namespace Packing.ProductLimit
open Classical TauCeti TauCeti.PDE
open HeatDomain (testFunctions eigenvalue mass energy embedTestsW)

variable {d : ℕ} {U : Set (X d)}

abbrev H (U : Set (X d)) := Lp ℝ 2 (volume.restrict U)

abbrev Form {d : ℕ} {U : Set (X d)} (ho : IsOpen U) :=
  W1p0 volume (⟨U,ho⟩ : TopologicalSpace.Opens (X d)) 2

def InForm (ho : IsOpen U) (b : H U) : Prop :=
  ∃ u : Form ho, W1p0.valueL u = b

/-- Distributional eigenvalue equation on the smooth test core. -/
def Green (U : Set (X d)) (b : H U) (w : ℝ) : Prop :=
  ∀ u ∈ testFunctions U, (∫ x in U, b x * (-Δ u x)) = w * ∫ x in U, b x * u x

def value (ho : IsOpen U) : testFunctions U →ₗ[ℝ] H U :=
  (W1p0.valueL (mu := volume) (Omega := ⟨U,ho⟩) (p := 2)).toLinearMap.comp (embedTestsW ho 2)

theorem value_ae (ho : IsOpen U) (u : testFunctions U) :
    (value ho u : X d → ℝ) =ᵐ[volume.restrict U] u.val := by
  change ⇑(W1p0.valueL (embedTestsW ho 2 u)) =ᵐ[volume.restrict U] u.val
  rw [W1p0.valueL_apply]
  exact HeatDomain.value_embedTestsW_ae ho 2 u

theorem value_mass (ho : IsOpen U) (u : testFunctions U) :
    mass u.val = ‖value ho u‖^2 := HeatDomain.mass_embedTestsW_valueL ho u

theorem inner_value (ho : IsOpen U) (b : H U) (u : testFunctions U) :
    ⟪b, value ho u⟫_ℝ = ∫ x in U, b x * u.val x := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [value_ae ho u] with x hx
  rw [Real.inner_apply, hx, mul_comm]

theorem green_test (ho : IsOpen U) (v : W1p0 volume ⟨U, ho⟩ 2) (u : testFunctions U) :
    dirichletBilin v (embedTestsW ho 2 u) =
      ∫ x in U, (W1p0.valueL v) x * (-Δ u.val x) := by
  rw [dirichletBilin_eq_energyFormH1, HeatDomain.coe_embedTestsW,
    energyFormH1_one_zero_zero_ofTestFunctionₗ_eq_neg_integral_laplacian_smul
      Filter.EventuallyEq.rfl, HeatDomain.asTestFunction_coe, W1p0.valueL_apply]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U) (fun x hx => by
    rw [image_eq_zero_of_notMem_tsupport (fun h => hx (u.property.2.2 (tsupport_laplacian_subset _ h))),
      zero_smul]), ← integral_neg]
  exact integral_congr_ae (Eventually.of_forall fun x => by simp only [smul_eq_mul]; ring)

theorem energy_test (ho : IsOpen U) (u : testFunctions U) :
    energy u.val = ∫ x in U, u.val x * (-Δ u.val x) := by
  have h := green_test ho (embedTestsW ho 2 u) u
  rw [dirichletBilin_self, dirichletEnergy_def, ← HeatDomain.energy_embedTestsW] at h
  refine h.trans (integral_congr_ae ?_)
  filter_upwards [value_ae ho u] with x hx
  exact congrArg (· * (-Δ u.val x)) hx

theorem green_basis (hd : 1 ≤ d) (ho : IsOpen U) (hb : IsBounded U) (hn : U.Nonempty) :
    ∃ b : HilbertBasis ℕ ℝ (H U), (∀ i, Green U (b i) (eigenvalue U i)) ∧
      ∀ i, InForm ho (b i) := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨b,v,hv,he,_⟩ := exists_hilbertBasis_dirichletVariationalEigenvalue
    (Omega := ⟨U,ho⟩) hn hb.measure_lt_top.ne
  refine ⟨b, fun i u hu => ?_, fun j => ⟨v j, (W1p0.valueL_apply _).trans (hv j)⟩⟩
  let t : testFunctions U := ⟨u,hu⟩
  have h := he i (embedTestsW ho 2 t)
  rw [green_test, W1p0.valueL_apply, hv, HeatDomain.variational_eq (Ω := ⟨U,ho⟩)
    hd hn hb.measure_lt_top.ne, dirichletL2Inner_def, hv] at h
  rw [← inner_value ho (b i) t]
  change _ = _ * ⟪b i, W1p0.valueL (embedTestsW ho 2 t)⟫_ℝ
  rw [W1p0.valueL_apply]
  exact h

theorem expansion {ι : Type} (ho : IsOpen U) (b : HilbertBasis ι ℝ (H U)) {w : ι → ℝ}
    (hg : ∀ i, Green U (b i) (w i)) (u : testFunctions U) :
    HasSum (fun i => w i * ⟪b i, value ho u⟫_ℝ ^ 2) (energy u.val) := by
  have hp : MemLp (fun x => -Δ u.val x) 2 (volume.restrict U) :=
    ((u.property.1.of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)).continuous_laplacian.neg).memLp_of_hasCompactSupport
      (u.property.2.1.laplacian.neg)
  let v := hp.toLp _
  have he : ⟪value ho u,v⟫_ℝ = energy u.val := by
    rw [energy_test ho, MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [value_ae ho u, hp.coeFn_toLp] with x hx hy
    dsimp only [v]
    rw [Real.inner_apply,hx,hy,mul_comm]
  rw [← he]
  refine (b.hasSum_inner_mul_inner (value ho u) v).congr_fun fun i => ?_
  have hi : ⟪b i,v⟫_ℝ = w i * ⟪b i,value ho u⟫_ℝ := by
    rw [inner_value, ← hg i u.val u.property, MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hp.coeFn_toLp] with x hx
    dsimp only [v]
    rw [Real.inner_apply, hx, mul_comm]
  rw [hi, real_inner_comm (value ho u)]
  ring

end Packing.ProductLimit
