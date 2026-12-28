-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.20 - Match the chosen heat basis to smooth weak eigenmodes and prove the finite energy inequality.
module
public import Packing.Core
public import Packing.Product.BaseHeat
public import HeatDomain.SmoothModes

@[expose] public noncomputable section
open MeasureTheory Set Filter
open scoped InnerProductSpace ComplexConjugate Topology ContDiff ENNReal
namespace Packing.TensorModes
open Packing.Product
variable {n r : ℕ}

open HeatDomain PaperLib.RiemannianGeometry TauCeti TauCeti.Manifold
open scoped Manifold
variable {U : Set (X n)}

/-- Identify an arbitrary heat basis with weak Dirichlet modes. This also
handles arbitrary orthogonal changes of basis in repeated eigenspaces. -/
theorem weakBasis (h : RegularData U)
    (F : SpectralFlow (riemannianVolume (𝓡 n) (X n)) U) :
    ∃ M : HeatDomain.Modes h, M.b = F.basis := by
  classical
  obtain ⟨b, eig, u, φ, hm, hn, _, hj, he, hr, hc, hb, _, hk, _⟩ :=
    exists_eigenbasis_domainHeatKernel (𝓡 n) h.rank h.opens h.nonempty h.compact
  have hi : eigenvalue U = eig := funext fun k => (identify h b eig u hm hj he k).2
  have hheat (k : ℕ) : F.heat 1 (b k) = Real.exp (-eig k * 1) • b k := by
    refine Eq.trans (b := (modelFlow h).heat 1 (b k)) ?_
      (dirichletHeatSemigroup_apply_eigenbasis (𝓡 n) h.rank h.opens h.nonempty h.compact
        b eig hn hr zero_le_one k)
    exact Lp.ext ((F.represents one_pos _).trans ((modelFlow h).represents one_pos _).symm)
  let c (i j : ℕ) := ⟪b j,F.basis i⟫_ℝ
  have hz (i j : ℕ) (hij : eig j ≠ eigenvalue U i) : c i j = 0 := by
    have e := F.symm 1 (b j) (F.basis i)
    erw [hheat, F.heat_modes 1 zero_le_one, real_inner_smul_left, real_inner_smul_right,
      mul_one, mul_one] at e
    exact (mul_eq_mul_right_iff.mp e).resolve_left (fun hh =>
      hij (neg_injective (Real.exp_injective hh)))
  have ht : Tendsto eig atTop atTop := hi ▸ (bounded_identification h).2.2.2.1
  have hf (i : ℕ) : {j | eig j = eigenvalue U i}.Finite := by
    obtain ⟨N,hN⟩ := (ht.eventually_gt_atTop (eigenvalue U i)).exists_forall_of_atTop
    exact (Set.finite_Iio N).subset (fun j hj => lt_of_not_ge (fun gj => (hN j gj).ne' hj))
  let S (i : ℕ) := (hf i).toFinset
  have hS (i j : ℕ) : j ∈ S i ↔ eig j = eigenvalue U i := (hf i).mem_toFinset
  have rep (i : ℕ) : ∑ j ∈ S i, c i j • b j = F.basis i := by
    have hs : HasSum (fun j => c i j • b j) (F.basis i) := by
      exact (b.hasSum_repr (F.basis i)).congr_fun fun j =>
        congrArg (fun a : ℝ => a • b j) (b.repr_apply_apply (F.basis i) j).symm
    exact (hasSum_sum_of_ne_finset_zero (s := S i) (f := fun j => c i j • b j)
      fun j hj' => by rw [hz i j (mt (hS i j).mpr hj'),zero_smul]).unique hs
  have hbound (j : ℕ) : ∃ B, ∀ x ∈ U, |φ j x| ≤ B := by
    let C := (4 * Real.pi * 1) ^ (-(n:ℝ)/2)
    refine ⟨Real.sqrt (C / Real.exp (-eig j * 1)), fun x hx => ?_⟩
    obtain ⟨hs,heq⟩ := hk x hx x hx one_pos
    have hp := kernel_le_peak U one_pos x x
    rw [kernel_eq_domain h, heq] at hp
    have hle := (hs.le_tsum j fun k _ => by
      rw [mul_assoc]
      exact mul_nonneg (Real.exp_pos _).le (mul_self_nonneg _)).trans hp
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs, le_div_iff₀ (Real.exp_pos _), sq, mul_comm _ (Real.exp _)]
    rwa [← mul_assoc]
  refine ⟨⟨F.basis, fun i => ∑ j ∈ S i, c i j • u j,
    fun i x => ∑ j ∈ S i, c i j * φ j x, ?_, ?_, ?_, ?_, ?_⟩,rfl⟩
  · intro i
    simp only [map_sum,map_smul,hj]
    exact rep i
  · intro i v
    erw [← rep i, sum_inner, Finset.mul_sum, energy_symm h, map_sum]
    refine Finset.sum_congr rfl fun j gj => ?_
    erw [map_smul,smul_eq_mul,energy_symm h,he, real_inner_smul_left,(hS i j).mp gj]
    ring!
  · intro i
    rw [contMDiffOn_iff_contDiffOn]
    exact ContDiffOn.sum (fun j _ => contDiffOn_const.mul (contMDiffOn_iff_contDiffOn.mp (hc j)))
  · intro i
    rw [← rep i]
    refine (Lp.coeFn_finsetSum (S i) (fun j => c i j • b j)).trans ?_
    have hrep : ∀ᵐ x ∂baseMeasure U, ∀ j, (c i j • b j : HilbertOn U) x = c i j * φ j x :=
      ae_all_iff.mpr fun j => by
        filter_upwards [Lp.coeFn_smul (c i j) (b j), hb j] with x hx hy
        rw [hx, Pi.smul_apply,smul_eq_mul,hy]
    filter_upwards [hrep] with x hx
    simp only [Finset.sum_apply,hx]
  · choose C hC using hbound
    intro i
    refine ⟨∑ j ∈ S i, |c i j| * C j, fun x hx =>
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)⟩
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hC j x hx) (abs_nonneg _)

theorem commonModes (h : RegularData U) (F : SpectralFlow volume U) :
    ∃ M : HeatDomain.Modes h, ∀ i,
      (F.basis i : X n → ℝ) =ᵐ[volume.restrict U] M.φ i := by
  suffices ∀ μ : Measure (X n), μ = riemannianVolume (𝓡 n) (X n) →
      ∀ G : SpectralFlow μ U, ∃ M : HeatDomain.Modes h, ∀ i,
        (G.basis i : X n → ℝ) =ᵐ[μ.restrict U] M.φ i from this _ (flat_volume n).symm F
  rintro _ rfl G
  obtain ⟨M,hM⟩ := weakBasis h G
  exact ⟨M, by rw [← hM]; exact M.represents⟩

theorem baseBessel (h : RegularData U) (M : HeatDomain.Modes h)
    (s : Finset ℕ) (u : testFunctions U) :
    ∑ i ∈ s, eigenvalue U i * (∫ x in U, M.φ i x * u.val x)^2 ≤ energy u.val := by
  let J := DomainH10.toLpRestrict (𝓡 n) h.opens
  let v := embedTests h u
  let c (i : ℕ) := ⟪M.b i, J v⟫_ℝ
  have hc (i) : c i = ∫ x in U, M.φ i x * u.val x := by
    have hv : (J v : X n → ℝ) =ᵐ[baseMeasure U] u.val :=
      (DomainH10.toLpRestrict_ofSmoothCompact_ae_eq (testsEquiv h u)).trans
        (Eventually.of_forall fun x => asSmooth_apply h u x)
    unfold c
    erw [L2.inner_def, ← flat_volume n]
    apply integral_congr_ae
    filter_upwards [hv,M.represents i] with x hx hi
    erw [hx,hi,Real.inner_apply,mul_comm]
  let w := ∑ i ∈ s, c i • M.u i
  have hproj (i) (hi : i ∈ s) : ⟪M.b i,J w⟫_ℝ = c i := by
    have hj : J w = ∑ j ∈ s, c j • M.b j := by
      simp only [w,J,map_sum,map_smul,M.values]
      rfl
    rw [hj]
    change ⟪M.b i,∑ j ∈ s, c j • M.b j⟫_ℝ = _
    simp [inner_sum,real_inner_smul_right,orthonormal_iff_ite.mp M.b.orthonormal,hi]
  have hzero : DomainH10.dirichletForm w (v-w) = 0 := by
    unfold w
    rw [energy_symm h,map_sum]
    apply Finset.sum_eq_zero
    intro i hi
    erw [map_smul,smul_eq_mul,energy_symm h,M.weak,map_sub,inner_sub_right]
    change c i * (eigenvalue U i * (c i - ⟪M.b i,J w⟫_ℝ)) = 0
    rw [hproj i hi,sub_self,mul_zero,mul_zero]
  have he : DomainH10.dirichletForm w v =
      ∑ i ∈ s, eigenvalue U i * (c i)^2 := by
    unfold w
    rw [energy_symm h,map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    erw [map_smul,smul_eq_mul,energy_symm h,M.weak]
    unfold c J
    ring
  have hn := DomainH10.dirichletForm_self_nonneg (v-w)
  rw [map_sub,energy_symm h (v-w) w,hzero,sub_zero,energy_symm h, map_sub,energy_symm h v w,he] at hn
  rw [energy_embed h]
  simp_rw [← hc]
  exact sub_nonneg.mp hn

end Packing.TensorModes
