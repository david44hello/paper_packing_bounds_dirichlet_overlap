-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Repeated Fourier trials for the cube estimate in section 3.
module
public import Packing.Core
public import Packing.Shell.Basis
public import Packing.Stability.Counts

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ComplexConjugate InnerProductSpace
namespace Packing.RepeatedTrials
open Classical Stability
variable {d n k r : ℕ} {R b A δ M : ℝ}

open HeatDomain PaperLib.RiemannianGeometry TauCeti TauCeti.Manifold
open scoped Manifold

variable {G : Set (X d)}

private theorem gradient (h : RegularData G) (w : Shell.Completion h) :
    ∃ g : Shell.Fields G,
      ‖g‖ ^ 2 = DomainH10.dirichletForm w w ∧
      ∀ u : testFunctions G, ⟪Shell.gradMap G G u, g⟫_ℂ =
          (DomainH10.dirichletForm w (embedTests h u) : ℂ) := by
  obtain ⟨_,g,u,hu,_,hg⟩ := Shell.mode_limit h (Subset.rfl) w
  have hc : Continuous (fun z : Shell.Completion h × Shell.Completion h =>
      DomainH10.dirichletForm z.1 z.2) := by fun_prop
  refine ⟨g, ?_, fun a => ?_⟩
  · have hh := tendsto_nhds_unique_of_eventuallyEq (hg.inner (𝕜 := ℂ) hg)
      (((hc.tendsto _).comp (hu.prodMk_nhds hu)).ofReal)
      (Eventually.of_forall fun j => Shell.grad_pair h (Subset.rfl) (u j) (u j))
    rw [inner_self_eq_norm_sq_to_K] at hh
    apply Complex.ofReal_inj.mp
    rw [Complex.ofReal_pow]
    exact hh
  · have hh := tendsto_nhds_unique_of_eventuallyEq
      ((tendsto_const_nhds (x := Shell.gradMap G G a)).inner (𝕜 := ℂ) hg)
      (((hc.tendsto _).comp ((tendsto_const_nhds (x := embedTests h a)).prodMk_nhds hu)).ofReal)
      (Eventually.of_forall fun j => Shell.grad_pair h (Subset.rfl) a (u j))
    rw [hh]
    dsimp only
    simp only [DomainH10.dirichletForm_apply]
    rw [real_inner_comm (embedTests h a) w,
      real_inner_comm (DomainH10.toLp (embedTests h a)) (DomainH10.toLp w)]

private theorem on_test (h : RegularData G) (u : testFunctions G) :
    (DomainH10.toLpRestrict (𝓡 d) h.opens (embedTests h u) : X d → ℝ)
      =ᵐ[baseMeasure G] u.val := by
  have he : (testsEquiv h u : Space d → ℝ) = u.val := asSmooth_coe h u
  rw [← he]
  exact DomainH10.toLpRestrict_ofSmoothCompact_ae_eq (testsEquiv h u)

private theorem base_eq (G : Set (X d)) : baseMeasure G = volume.restrict G := by
  unfold baseMeasure
  rw [flat_volume]

private theorem inner_integral (v w : HilbertOn G) {a b : X d → ℝ}
    (hv : (v : X d → ℝ) =ᵐ[baseMeasure G] a)
    (hw : (w : X d → ℝ) =ᵐ[baseMeasure G] b) :
    ⟪v,w⟫_ℝ = ∫ x in G, a x * b x := by
  rw [L2.inner_def, ← base_eq]
  refine integral_congr_ae ?_
  filter_upwards [hv,hw] with x hx hy
  rw [hx,hy,Real.inner_apply]

/-- v = (1 − Δ_G)⁻¹ 1 and its gradient, obtained from the H¹₀ form core.
Only boundedness and openness of the domain are used. -/
theorem resolvent (h : RegularData G) :
    ∃ (v : X d → ℝ) (g : Shell.Fields G),
      Potential G v 1 ∧ (∫ x in G, v x) = recovered G 1 ∧
      (∫ x in G, (1-v x)^2) + ‖g‖^2 = Packing.loss G ∧
      ∀ u : testFunctions G, ⟪Shell.gradMap G G u,g⟫_ℂ =
        ((∫ x in G, (1-v x) * u.val x : ℝ) : ℂ) := by
  obtain ⟨e,he,he'⟩ := constant_vector h
  let J : Shell.Completion h →L[ℝ] HilbertOn G := DomainH10.toLpRestrict (𝓡 d) h.opens
  let w := dirichletResolventH10 (𝓡 d) h.opens zero_lt_one e
  let v : HilbertOn G := J w
  have hv : v = dirichletResolventL2 (𝓡 d) h.opens zero_lt_one e :=
    (dirichletResolventL2_apply (𝓡 d) h.opens zero_lt_one e).symm
  obtain ⟨g,hg,hg'⟩ := gradient h w
  have hres : recovered G 1 = ⟪v,e⟫_ℝ := by
    have hh := bounded_loss_resolvent h zero_lt_one e he
    rw [hv]
    simpa only [div_one,one_mul] using! hh
  have hweak (z : Shell.Completion h) :
      DomainH10.dirichletForm w z = ⟪e-v,J z⟫_ℝ := by
    rw [inner_sub_left,eq_sub_iff_add_eq]
    unfold v J w
    erw [DomainH10.inner_toLpRestrict]
    simpa only [one_mul, DomainH10.massForm_apply] using!
      dirichletForm_add_mul_massForm_dirichletResolventH10 (𝓡 d) h.opens zero_lt_one e z
  have hdiff : (⇑(e-v) : X d → ℝ) =ᵐ[baseMeasure G] (fun x => 1 - v x) := by
    filter_upwards [he,Lp.coeFn_sub e v] with x hx hy
    rw [hy, Pi.sub_apply,hx]
  refine ⟨v,g,?_,?_,?_,fun u => ?_⟩
  · unfold Potential
    rw [← base_eq]
    refine ⟨Lp.aestronglyMeasurable _,?_⟩
    have hlo := dirichletResolventL2_nonneg (𝓡 d) h.opens zero_lt_one (f := e)
      (he.mono (fun x hx => show 0 ≤ e x by rw [hx]; exact zero_le_one))
    have hhi := dirichletResolventL2_le_const (𝓡 d) h.opens zero_lt_one (f := e) zero_le_one
      (he.mono (fun x hx => show e x ≤ 1 * 1 by rw [hx,one_mul]))
    rw [hv]
    exact (hlo.and hhi).mono (fun _ hx => hx)
  · rw [hres,inner_integral v e (ae_eq_refl _) he]
    simp
  · have hm : ⟪e-v,e-v⟫_ℝ = ∫ x in G, (1-v x)^2 := by
      simp only [inner_integral _ _ hdiff hdiff, sq]
    rw [← hm,hg,hweak,inner_sub_right,sub_add_cancel,inner_sub_left,he',← hres]
    change HeatDomain.vol G - (HeatDomain.vol G - Packing.loss G) = _
    ring
  · rw [hg', hweak,inner_integral (e-v) (J (embedTests h u)) hdiff (on_test h u)]

end Packing.RepeatedTrials
