-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Identify the sorted product eigenbasis with the variational spectrum of the box.
module
public import Packing.Core
public import Packing.Base
public import Packing.ProductLimit.Trace
public import Packing.ProductLimit.Layer
public import TauCeti.Order.Northcott.Enumeration

@[expose] public noncomputable section
open MeasureTheory Bornology Filter Set Topology
open scoped RealInnerProductSpace ContDiff
open InnerProductSpace Laplacian
namespace Packing.ProductLimit
open Classical TauCeti TauCeti.PDE
open HeatDomain (testFunctions eigenvalue mass energy embedTestsW)

variable {d : ℕ} {U : Set (X d)}

/-- Density of compact tests upgrades the distributional equation to the
weak eigenvalue equation once zero boundary values have been established. -/
theorem weak_equation (ho : IsOpen U) (u : Form ho) {a : ℝ}
    (hg : Green U (W1p0.valueL u) a) (v : Form ho) :
    dirichletBilin u v = a * dirichletL2Inner u v := by
  let G : Form ho →L[ℝ] Lp (X d) 2 (volume.restrict U) :=
    W1p.gradient.comp (w1p0Submodule volume ⟨U,ho⟩ 2).toSubmodule.subtypeL
  have h₁ : Continuous (fun w : Form ho => dirichletBilin u w) := by
    simp only [dirichletBilin_def]
    exact continuous_const.inner G.continuous
  have h₂ : Continuous (fun w : Form ho => a * dirichletL2Inner u w) := by
    simp only [dirichletL2Inner_def, ← W1p0.valueL_apply]
    exact continuous_const.mul (continuous_const.inner W1p0.valueL.continuous)
  refine (HeatDomain.embedTestsW_dense ho 2).induction_on v (isClosed_eq h₁ h₂) ?_
  intro z
  rw [green_test, hg z.val z.property, ← inner_value ho _ z, dirichletL2Inner_def,
    W1p0.valueL_apply]
  change _ * ⟪_, W1p0.valueL (embedTestsW ho 2 z)⟫_ℝ = _
  rw [W1p0.valueL_apply]

/-- A complete family of distributional eigenvectors belonging to the form
domain determines the variational spectrum, with repetitions. -/
theorem spectrum_of_basis {ι : Type} [Infinite ι] (hd : 1 ≤ d)
    (ho : IsOpen U) (hb : IsBounded U) (hn : U.Nonempty)
    (b : HilbertBasis ι ℝ (H U)) (w : ι → ℝ)
    (hf : ∀ E, {i | w i ≤ E}.Finite) (hg : ∀ i, Green U (b i) (w i))
    (hv : ∀ i, InForm ho (b i)) :
    ∃ e : ℕ ≃ ι, ∀ j, eigenvalue U j = w (e j) := by
  obtain ⟨e,hm⟩ := exists_equiv_monotone_comp_of_finite_setOf_le w hf
  let c := HilbertBasis.mk (b.orthonormal.comp e e.injective)
    (by rw [e.surjective.range_comp, b.dense_span])
  have hc (j : ℕ) : c j = b (e j) := by simp [c]
  choose u hu using fun j => (show ∃ v : Form ho, W1p0.valueL v = b (e j) from hv (e j))
  have hval (j : ℕ) : W1p.value (u j : W1p volume ⟨U,ho⟩ 2) = c j :=
    (W1p0.valueL_apply _).symm.trans ((hu j).trans (hc j).symm)
  have he (j : ℕ) (v : Form ho) :
      dirichletBilin (u j) v = (w ∘ e) j * dirichletL2Inner (u j) v :=
    weak_equation ho _ (by rw [hu]; exact hg _) _
  have h := dirichletVariationalEigenvalue_and_counting_of_hilbertBasis
    (basis := c) (eigvec := u) hm (tendsto_comp_atTop_of_finite_setOf_le hf e.injective) hval he
  exact ⟨e, fun j => (HeatDomain.variational_eq (Ω := ⟨U,ho⟩) hd hn hb.measure_lt_top.ne j).symm.trans
    (h.1 j)⟩

theorem box_ne {n : ℕ} {B : Set (X n)} (hne : B.Nonempty)
    (r : ℕ) {R : ℝ} (hR : 0 < R) : (productBox B r R).Nonempty := by
  obtain ⟨x,hx⟩ := hne
  obtain ⟨y,hy⟩ := cube_nonempty r hR
  refine ⟨glue x y, ?_⟩
  change splitX n r (glue x y) ∈ B ×ˢ cube r R
  rw [split_glue]
  exact ⟨hx,hy⟩

/-- Separation of variables for the variational eigenvalues in §9.
The box has arbitrary bounded open base. Products belong to the form domain
by approximation and the weak equation follows by slicing tests. -/
theorem product_spectrum {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) (B : Set (X n))
    (ho : IsOpen B) (hb : IsBounded B) (hne : B.Nonempty) (R : ℝ) (hR : 0 < R) :
    ∃ e : ℕ ≃ ℕ × ℕ, ∀ j, eigenvalue (productBox B r R) j =
      eigenvalue B (e j).1 + eigenvalue (cube r R) (e j).2 := by
  have co := cube_open r R
  have cb := cube_bounded r R
  have cn := cube_nonempty r hR
  obtain ⟨b,hg,hv⟩ := green_basis hn ho hb hne
  obtain ⟨c,hg',hv'⟩ := green_basis hr co cb cn
  let w := fun i : ℕ × ℕ => eigenvalue B i.1 + eigenvalue (cube r R) i.2
  have hf (E : ℝ) : {i | w i ≤ E}.Finite := by
    refine ((finite_spectrum hn ho hb hne E).prod (finite_spectrum hr co cb cn E)).subset ?_
    intro i hi
    exact ⟨(le_add_of_nonneg_right (HeatDomain.eigenvalue_nonneg hr co cn i.2)).trans hi,
      (le_add_of_nonneg_left (HeatDomain.eigenvalue_nonneg hn ho hne i.1)).trans hi⟩
  refine spectrum_of_basis (by omega) (box_open r ho R) (box_bounded r hb R) (box_ne hne r hR)
    (jointBasis ho b c) w hf ?_ ?_
  · intro i
    rw [joint_apply]
    exact joint_green ho hb (hg i.1) (hg' i.2)
  · intro i
    rw [joint_apply]
    exact paired_inForm ho hb b c hg hg' (hv i.1) (hv' i.2)

end Packing.ProductLimit
