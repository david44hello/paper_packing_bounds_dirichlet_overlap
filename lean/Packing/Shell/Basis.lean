-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - The Fourier shell estimates for nested domains in Section 2.
module
public import Packing.Shell.Torsion
public import HeatDomain.SmoothModes
import TauCeti.MeasureTheory.Function.Lp.Norm

@[expose] public noncomputable section
open MeasureTheory Set Module
open scoped InnerProductSpace
namespace Packing.Shell
variable {d : ℕ} {t : ℝ}

open HeatDomain PaperLib.RiemannianGeometry Filter TauCeti TauCeti.Manifold
open scoped Manifold
open scoped Topology ComplexConjugate ENNReal ContDiff

variable {S F : Set (X d)}

theorem value_mem (S : Set (X d)) (u : testFunctions F) :
    MemLp (fun x => (u.val x : ℂ)) 2 (volume.restrict S) :=
  (u.property.1.continuous.ofReal.memLp_of_hasCompactSupport
    (u.property.2.1.comp_left Complex.ofReal_zero)).restrict S

def valueMap (F S : Set (X d)) : testFunctions F →ₗ[ℝ] Hspace S where
  toFun u := (value_mem S u).toLp _
  map_add' u v := by
    apply Lp.ext
    refine ((value_mem S (u+v)).coeFn_toLp.trans ?_).trans (Lp.coeFn_add _ _).symm
    filter_upwards [(value_mem S u).coeFn_toLp, (value_mem S v).coeFn_toLp] with x hu hv
    simp [hu,hv]
  map_smul' c u := by
    apply Lp.ext
    refine ((value_mem S (c • u)).coeFn_toLp.trans ?_).trans (Lp.coeFn_smul _ _).symm
    filter_upwards [(value_mem S u).coeFn_toLp] with x hu
    simp [hu,Complex.real_smul]

theorem value_ae (S : Set (X d)) (u : testFunctions F) :
    (⇑(valueMap F S u)) =ᵐ[volume.restrict S] fun x => (u.val x : ℂ) :=
  (value_mem S u).coeFn_toLp

theorem grad_ae (S : Set (X d)) (u : testFunctions F) :
    (⇑(gradMap F S u)) =ᵐ[volume.restrict S] realGrad u :=
  (grad_mem S u).coeFn_toLp

theorem value_mass (hfs : F ⊆ S) (u : testFunctions F) :
    ‖valueMap F S u‖^2 = mass u.val := by
  rw [Lp.norm_def, ← integral_norm_sq_eq_toReal_eLpNorm_sq (Lp.memLp _).aestronglyMeasurable]
  calc
    _ = ∫ x in S, (u.val x)^2 := by
      refine integral_congr_ae ?_
      filter_upwards [value_ae S u] with x hx
      simp [hx, Real.norm_eq_abs]
    _ = _ := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      have he := image_eq_zero_of_notMem_tsupport
        (show x ∉ tsupport u.val from fun h => hx (hfs (u.property.2.2 h)))
      simp [he]

theorem value_real (u v : testFunctions F) :
    (⟪valueMap F S u,valueMap F S v⟫_ℂ).im = 0 := by
  suffices conj ⟪valueMap F S u, valueMap F S v⟫_ℂ = ⟪valueMap F S u,valueMap F S v⟫_ℂ by
    have h := congrArg Complex.im this
    rw [Complex.conj_im] at h
    linarith
  rw [L2.inner_def, ← integral_conj]
  apply integral_congr_ae
  filter_upwards [value_ae S u, value_ae S v] with x hx hy
  simp [hx,hy,RCLike.inner_apply]

private theorem polarize {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {u v : E} (hi : (⟪u,v⟫_ℂ).im = 0) :
    ⟪u,v⟫_ℂ = ((‖u+v‖^2 - ‖u‖^2 - ‖v‖^2 : ℝ) / 2 : ℝ) := by
  apply Complex.ext
  · rw [Complex.ofReal_re, @norm_add_sq ℂ]
    change (⟪u,v⟫_ℂ).re = (‖u‖^2 + 2 * (⟪u,v⟫_ℂ).re + ‖v‖^2 - ‖u‖^2 - ‖v‖^2)/2
    ring
  rw [Complex.ofReal_im]; exact hi

variable (h : RegularData F)
abbrev Completion := DomainH10 (𝓡 d) h.opens

theorem value_pair (hfs : F ⊆ S) (u v : testFunctions F) :
    ⟪valueMap F S u,valueMap F S v⟫_ℂ =
      (⟪DomainH10.toLpRestrict (𝓡 d) h.opens (embedTests h u),
        DomainH10.toLpRestrict (𝓡 d) h.opens (embedTests h v)⟫_ℝ : ℂ) := by
  rw [polarize (value_real u v), ← map_add]
  simp only [value_mass hfs, mass_embed h]
  simp only [map_add, norm_add_sq_real]
  push_cast
  ring

theorem grad_pair (hfs : F ⊆ S) (u v : testFunctions F) :
    ⟪gradMap F S u,gradMap F S v⟫_ℂ =
      (DomainH10.dirichletForm (embedTests h u) (embedTests h v) : ℂ) := by
  rw [polarize (grad_real u v), ← map_add]
  simp only [grad_energy hfs, energy_embed h]
  simp only [DomainH10.dirichletForm_apply]
  simp only [map_add, inner_add_left, inner_add_right]
  rw [real_inner_comm (embedTests h v) (embedTests h u),
    real_inner_comm (DomainH10.toLp (embedTests h v)) (DomainH10.toLp (embedTests h u))]
  push_cast
  ring

theorem mode_limit (hfs : F ⊆ S) (w : Completion h) :
    ∃ (x : Hspace S) (g : Fields S) (u : ℕ → testFunctions F),
      Tendsto (fun j => embedTests h (u j)) atTop (𝓝 w) ∧
      Tendsto (fun j => valueMap F S (u j)) atTop (𝓝 x) ∧
      Tendsto (fun j => gradMap F S (u j)) atTop (𝓝 g) := by
  obtain ⟨z,hz,hw⟩ := mem_closure_iff_seq_limit.mp (embedTests_dense h w)
  choose u hu using hz
  have hu : Tendsto (fun i => embedTests h (u i)) atTop (𝓝 w) :=
    hw.congr (fun i => (hu i).symm)
  have hdist (v : testFunctions F) :
      ‖valueMap F S v‖^2 + ‖gradMap F S v‖^2 = ‖embedTests h v‖^2 := by
    rw [value_mass hfs, grad_energy hfs, mass_embed h, energy_embed h,
      ← real_inner_self_eq_norm_sq, DomainH10.inner_toLpRestrict,
      DomainH10.dirichletForm_apply, ← real_inner_self_eq_norm_sq, add_sub_cancel]
  have hc : CauchySeq (fun j => (valueMap F S (u j), gradMap F S (u j))) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨n,hn⟩ := Metric.cauchySeq_iff.mp hu.cauchySeq ε hε
    refine ⟨n, fun i hi j hj => ?_⟩
    have h0 := hn i hi j hj
    simp only [dist_eq_norm, ← map_sub] at h0
    rw [Prod.dist_eq]
    simp only [dist_eq_norm, ← map_sub, max_lt_iff]
    have hh := hdist (u i-u j)
    constructor <;> nlinarith [norm_nonneg (embedTests h (u i-u j)),
      sq_nonneg ‖valueMap F S (u i-u j)‖, sq_nonneg ‖gradMap F S (u i-u j)‖]
  obtain ⟨p,hp⟩ := cauchySeq_tendsto_of_complete hc
  exact ⟨p.1,p.2,u,hu,(continuous_fst.tendsto p).comp hp,(continuous_snd.tendsto p).comp hp⟩


abbrev Pair (S : Set (X d)) := Hspace S × Fields S

def pairOf (F S : Set (X d)) (u : testFunctions F) : Pair S :=
  (valueMap F S u, gradMap F S u)

def graph (F S : Set (X d)) : Submodule ℂ (Pair S) :=
  (Submodule.span ℂ (range (pairOf F S))).topologicalClosure

theorem pair_mem (S : Set (X d)) (u : testFunctions F) : pairOf F S u ∈ graph F S :=
  Submodule.le_topologicalClosure _ <| Submodule.subset_span <| mem_range_self u

theorem graph_induction {C : Pair S → Prop} (hc : IsClosed {z | C z})
    (hp : ∀ u : testFunctions F, C (pairOf F S u))
    (ha : ∀ x y, C x → C y → C (x+y))
    (hm : ∀ (c : ℂ) x, C x → C (c • x)) :
    ∀ z ∈ graph F S, C z := by
  refine fun z hz => closure_minimal ?_ hc hz
  intro x hx
  change C x
  induction hx using Submodule.span_induction with
  | mem x hx => obtain ⟨u,rfl⟩ := hx; exact hp u
  | zero => change C (0,0); simpa [pairOf] using hp 0
  | add x y _ _ hx hy => exact ha x y hx hy
  | smul c x _ hx => exact hm c x hx

theorem mode_family (hd : 2 ≤ d) (hf : IsOpen F) (hb : Bornology.IsBounded F)
    (hfs : F ⊆ S) (a : ℝ) :
    ∃ (f : Fin (count F a) → Hspace S) (g : Fin (count F a) → Fields S),
      Orthonormal ℂ f ∧ (∀ i, (f i,g i) ∈ graph F S) ∧
      (∀ i j, ⟪g i,g j⟫_ℂ = if i = j then (eigenvalue F i : ℂ) else 0) := by
  classical
  rcases F.eq_empty_or_nonempty with he|hne
  · have h0 : count F a = 0 := by simp [count,he]
    have : IsEmpty (Fin (count F a)) := by rw [h0]; infer_instance
    exact ⟨0,0,Orthonormal.of_isEmpty _,fun i => isEmptyElim i, fun i => isEmptyElim i⟩
  let hr : RegularData F := ⟨by omega, hf,hb,hne⟩
  obtain ⟨B⟩ := HeatDomain.modes_exist hr
  choose x g u hu hx hg using fun i : Fin (count F a) => mode_limit hr hfs (B.u i)
  refine ⟨x,g,orthonormal_iff_ite.mpr ?_,?_,?_⟩
  · intro i j
    let L := DomainH10.toLpRestrict (𝓡 d) hr.opens
    have hi := (L.continuous.tendsto _).comp (hu i)
    have hj := (L.continuous.tendsto _).comp (hu j)
    have h₁ := (hx i).inner (𝕜 := ℂ) (hx j)
    have h₂ := (hi.inner (𝕜 := ℝ) hj).ofReal
    have hh := tendsto_nhds_unique_of_eventuallyEq h₁ h₂
      (Eventually.of_forall fun n => value_pair hr hfs (u i n) (u j n))
    rw [hh]
    unfold L
    rw [B.values,B.values]
    erw [orthonormal_iff_ite.mp B.b.orthonormal]
    simp [Fin.val_inj, apply_ite Complex.ofReal]
  · intro i
    exact (show IsClosed ((graph F S) : Set (Pair S)) from isClosed_closure).mem_of_tendsto
      ((hx i).prodMk_nhds (hg i)) (Eventually.of_forall fun n => pair_mem S (u i n))
  intro i j
  have h₁ := (hg i).inner (𝕜 := ℂ) (hg j)
  have hc : Continuous (fun z : Completion hr × Completion hr =>
      DomainH10.dirichletForm z.1 z.2) := by fun_prop
  have h₂ := ((hc.tendsto _).comp ((hu i).prodMk_nhds (hu j))).ofReal
  have hh := tendsto_nhds_unique_of_eventuallyEq h₁ h₂
    (Eventually.of_forall fun n => grad_pair hr hfs (u i n) (u j n))
  rw [hh]
  dsimp only
  rw [B.weak,B.values,orthonormal_iff_ite.mp B.b.orthonormal]
  simp [Fin.val_inj, apply_ite Complex.ofReal]

end Packing.Shell
