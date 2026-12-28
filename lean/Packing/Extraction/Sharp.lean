-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Spectral projections and disjoint extraction in Section 7.
module
public import Packing.Core
public import Packing.Extraction.Projection

@[expose] public noncomputable section
open Bornology Filter MeasureTheory Set HeatDomain TauCeti TauCeti.Manifold
open PaperLib.RiemannianGeometry
open scoped InnerProductSpace RealInnerProductSpace Topology ENNReal Function
namespace Packing.Extraction
variable {d m : ℕ} {U V : Set (X d)} {s t k : ℝ}

open scoped Manifold
set_option maxHeartbeats 450000

section
variable (h : RegularData U)

/-- Choose a spectral flow with its weak eigenvectors, using the volume
identity to record that transfer to Euclidean L² preserves representatives. -/
theorem aligned_flow :
    ∃ F : SpectralFlow volume U, ∃ L : HilbertOn U ≃ₗᵢ[ℝ] L2On volume U,
      (∀ f x, L f x = f x) ∧ ∀ i j : ℕ,
        eigenvalue U i ≠ eigenvalue U j →
        ∀ M : Modes h, ⟪F.basis i, L (M.b j)⟫_ℝ = 0 := by
  rw [← flat_volume d]
  obtain ⟨b,eig,u,φ,hm,hn,_,hj,he,hr,_⟩ :=
    exists_eigenbasis_domainHeatKernel (𝓡 d) h.rank h.opens h.nonempty h.compact
  have hi := identify h b eig u hm hj he
  let F : SpectralFlow (riemannianVolume (𝓡 d) (Space d)) U :=
    ⟨modelFlow h,b,by
      intro t ht i
      rw [(hi i).2]
      exact dirichletHeatSemigroup_apply_eigenbasis (𝓡 d) h.rank h.opens h.nonempty h.compact
        b eig hn hr ht i,by
      intro a ha i
      rw [(hi i).2]
      exact hr i ha⟩
  refine ⟨F,LinearIsometryEquiv.refl ℝ _,fun _ _ => rfl,?_⟩
  intro i j hij M
  change ⟪b i,M.b j⟫_ℝ = 0
  have e := energy_symm h (u i) (M.u j)
  erw [he,M.weak,hj,M.values,← (hi i).2,real_inner_comm (b i)] at e
  exact (mul_eq_zero.mp ((sub_mul _ _ _).trans (sub_eq_zero.mpr e))).resolve_left (sub_ne_zero.mpr hij)

end

/-- Sharp diagonal domination preceding Lemma 7.2. -/
theorem sharp_density {h : RegularData U} (M : Modes h) (x : X d) :
    density M x ≤ Real.sqrt (Real.exp 1) * Real.sqrt (peak d 1) := by
  unfold density
  by_cases hx : x ∈ U
  · rw [indicator_of_mem hx]
    let S := band h 1
    let f := pointVector M S x
    obtain ⟨F,L,hL,horth⟩ := aligned_flow h
    have hmem : L f ∈ LowModes.modeSpan F.basis S := by
      have he (i : ℕ) (hi : i ∉ S) : F.basis.repr (L f) i = 0 := by
        rw [HilbertBasis.repr_apply_apply]
        simp only [f,pointVector,map_sum,map_smul,inner_sum,real_inner_smul_right]
        apply Finset.sum_eq_zero
        intro j hj
        rw [horth i j (fun hval => hi (mem_band.mpr (hval ▸ mem_band.mp hj))) M,mul_zero]
      have hv : L f = ∑ i ∈ S, F.basis.repr (L f) i • F.basis i :=
        (F.basis.hasSum_repr (L f)).unique (hasSum_sum_of_ne_finset_zero
          (s := S) fun i hi => by rw [he i hi,zero_smul])
      rw [hv]
      exact Submodule.sum_mem _ fun i hi =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,hi,rfl⟩)
    have hh := LowModes.evol_essential_bound F h S (fun _ hi => mem_band.mp hi)
      (le_refl (0:ℝ)) (show 0 < (1:ℝ)/2 by norm_num) (L f)
    rw [LowModes.evol_zero _ _ _ hmem,L.norm_map,zero_add,show 2*(1/2:ℝ) = 1 by norm_num] at hh
    let g := fun p => ∑ i ∈ S, M.φ i x * M.φ i p
    let C := Real.sqrt (peak d 1) * (Real.exp (1/2) * ‖f‖)
    have hm : baseMeasure U = volume.restrict U := by rw [baseMeasure,flat_volume]
    have hr : (L f : X d → ℝ) =ᵐ[volume.restrict U] g := by
      refine EventuallyEq.trans (Eventually.of_forall (hL f)) ?_
      exact (M.linear_combination_ae S (fun i => M.φ i x)).filter_mono (ae_mono hm.ge)
    have hgc : ContinuousOn g U :=
      continuousOn_finsetSum _ fun i _ => continuousOn_const.mul (M.smooth i).continuousOn
    have heq : (fun p => min (g p) C) =ᵐ[volume.restrict U] g := by
      filter_upwards [hh,hr] with p h1 h2
      exact min_eq_left (h2 ▸ (le_abs_self _).trans h1)
    have hle : g x ≤ C := min_eq_left_iff.mp
      (Measure.eqOn_open_of_ae_eq heq h.isOpen (hgc.inf continuousOn_const) hgc hx)
    have hg : g x = diagSq M S x := by simp only [g,diagSq,sq]
    have hn : ‖f‖ = radius M S x := by
      rw [radius,← pointVector_norm,Real.sqrt_sq (norm_nonneg _)]
    have he : Real.sqrt (Real.exp 1) = Real.exp (1/2) := by
      rw [← Real.exp_half]
    unfold C at hle
    rw [hg,← radius_sq,hn, mul_left_comm, ← mul_assoc,← he] at hle
    have h0 : 0 ≤ radius M S x := Real.sqrt_nonneg _
    change radius M S x ≤ _
    rcases h0.eq_or_lt with hz | hz
    · rw [← hz]; positivity
    rw [sq] at hle
    exact le_of_mul_le_mul_right hle hz
  · rw [indicator_of_notMem hx]; positivity

end Packing.Extraction
