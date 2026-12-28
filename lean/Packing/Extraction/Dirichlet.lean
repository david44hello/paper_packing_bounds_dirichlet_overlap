-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Spectral projections and disjoint extraction in Section 7.
module
public import TauCeti.Analysis.Sobolev.W1p.Extension
public import TauCeti.Analysis.Sobolev.W1p.VanishingBoundary
public import TauCeti.Analysis.Sobolev.W1p.ContDiff
public import TauCeti.Analysis.Sobolev.W1p.Multiplication
public import TauCeti.MeasureTheory.Integral.Exp.Decay
public import Packing.Core
public import Packing.Extraction.Count

@[expose] public noncomputable section
open Bornology Filter MeasureTheory Set HeatDomain TauCeti TauCeti.Manifold
open PaperLib.RiemannianGeometry
open scoped InnerProductSpace RealInnerProductSpace Topology ENNReal Function
namespace Packing.Extraction
variable {d m : ℕ} {U V : Set (X d)} {s t k : ℝ}

open Metric

open TopologicalSpace
attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

set_option maxHeartbeats 800000
abbrev Dom (Ω : Opens (X d)) : Type := W1p0 volume Ω 2
variable {Ω F : Opens (X d)}

def valL (Ω : Opens (X d)) : Dom Ω →L[ℝ] Lp ℝ 2 (volume.restrict (Ω : Set (X d))) :=
  W1p.value.comp (w1p0Submodule volume Ω 2).toSubmodule.subtypeL
def gradL (Ω : Opens (X d)) : Dom Ω →L[ℝ] Lp (X d) 2 (volume.restrict (Ω : Set (X d))) :=
  W1p.gradient.comp (w1p0Submodule volume Ω 2).toSubmodule.subtypeL

def formOn {Y H G : Type}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    (J : Y →L[ℝ] H) (D : Y →L[ℝ] G) (t : ℝ) : Y →L[ℝ] Y →L[ℝ] ℝ :=
  (innerSL ℝ).bilinearComp J J + t • (innerSL ℝ).bilinearComp D D

def shifted (Ω : Opens (X d)) (t : ℝ) : Dom Ω →L[ℝ] Dom Ω →L[ℝ] ℝ :=
  formOn (valL Ω) (gradL Ω) t

theorem shifted_apply (t : ℝ) (u v : Dom Ω) : shifted Ω t u v =
    ⟪valL Ω u, valL Ω v⟫_ℝ + t * ⟪gradL Ω u, gradL Ω v⟫_ℝ := rfl

theorem shifted_self (t : ℝ) (u : Dom Ω) : shifted Ω t u u =
    ‖valL Ω u‖^2 + t * ‖gradL Ω u‖^2 := by
  rw [shifted_apply,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]

theorem shifted_coercive (ht : 0 < t) (hF : F ≤ Ω) :
    IsCoercive ((shifted Ω t).bilinearComp (W1p0.extendByZeroL hF)
      (W1p0.extendByZeroL hF)) := by
  refine ⟨min 1 t,lt_min one_pos ht,fun v => ?_⟩
  change min 1 t * ‖v‖ * ‖v‖ ≤ shifted Ω t _ _
  rw [mul_assoc, ← sq, shifted_self]
  change min 1 t * ‖(v : W1p volume F 2)‖^2 ≤
    ‖W1p.value (W1p0.extendByZeroL hF v : W1p volume Ω 2)‖^2 +
      t * ‖W1p.gradient (W1p0.extendByZeroL hF v : W1p volume Ω 2)‖^2
  rw [W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq,
    W1p0.norm_value_extendByZeroL, W1p0.norm_gradient_extendByZeroL, mul_add]
  exact add_le_add (mul_le_of_le_one_left (sq_nonneg _) (min_le_left _ _))
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _))

/-- The replacement is the orthogonal projection for the shifted form.
The error is weakly (1 − tΔ)-harmonic on the smaller open set. -/
theorem replace_exists (ht : 0 < t) (hF : F ≤ Ω) (u : Dom Ω) :
    ∃ z : Dom F, ∀ w : Dom F,
      shifted Ω t (u - W1p0.extendByZeroL hF z) (W1p0.extendByZeroL hF w) = 0 := by
  let E : Dom F →L[ℝ] Dom Ω := W1p0.extendByZeroL hF
  let B : Dom F →L[ℝ] Dom F →L[ℝ] ℝ := (shifted Ω t).bilinearComp E E
  have hc : IsCoercive B := shifted_coercive ht hF
  let f := (shifted Ω t u).comp E
  let g := (InnerProductSpace.toDual ℝ (Dom F)).symm f
  let z := hc.continuousLinearEquivOfBilin.symm g
  refine ⟨z,fun w => ?_⟩
  rw [map_sub]
  change f w - B z w = 0
  rw [← hc.continuousLinearEquivOfBilin_apply]
  simp only [z,ContinuousLinearEquiv.apply_symm_apply,g,InnerProductSpace.toDual_symm_apply,sub_self]




abbrev Sob (Ω : Opens (X d)) : Type := W1p volume Ω 2
abbrev pos (u : Sob Ω) : Sob Ω := W1p.posPart ENNReal.ofNat_ne_top u

theorem pos_rep (u : Sob Ω) : W1p.value (pos u) =ᵐ[volume.restrict (Ω : Set (X d))]
    fun x => max (W1p.value u x) 0 := by
  rw [pos,W1p.value_posPart]
  filter_upwards [Lp.coeFn_posPart (W1p.value u)] with x hx
  exact hx

/-- If a zero-boundary nonnegative function is continuous inside Ω and
vanishes off F, its restriction belongs to the Dirichlet space of F.
Clip first by compact tests, then by positive levels in F. -/
theorem restrict_zero (hF : F ≤ Ω) (hb : IsBounded (Ω : Set (X d))) (u : Sob Ω)
    (hu : u ∈ w1p0Submodule volume Ω 2) {f : X d → ℝ}
    (hr : W1p.value u =ᵐ[volume.restrict (Ω : Set (X d))] f)
    (hc : ContinuousOn f Ω) (hn : ∀ x ∈ Ω, 0 ≤ f x)
    (hs : ∀ x ∈ Ω, x ∉ F → f x = 0) :
    W1p.restrictL hF u ∈ w1p0Submodule volume F 2 := by
  let A := fun p : Sob Ω => pos (W1p.restrictL hF (p - pos (p-u)))
  have hA : Continuous A := by
    have hp : Continuous (@pos d Ω) := W1p.continuous_posPart ENNReal.ofNat_ne_top
    have hpF : Continuous (@pos d F) := W1p.continuous_posPart ENNReal.ofNat_ne_top
    exact hpF.comp
      ((W1p.restrictL (mu := volume) (p := 2) hF).continuous.comp
        (continuous_id.sub (hp.comp (continuous_id.sub continuous_const))))
  have hAu : A u = W1p.restrictL hF u := by
    have h0 : pos (0 : Sob Ω) = 0 := by
      apply W1p.ext_value
      simp [pos]
    dsimp only [A]
    rw [sub_self,h0,sub_zero]
    apply W1p.ext_value
    apply Lp.ext
    filter_upwards [pos_rep (W1p.restrictL hF u),W1p.value_restrictL_ae hF u,
      hr.filter_mono (ae_mono (Measure.restrict_mono hF le_rfl)),
      ae_restrict_mem F.isOpen.measurableSet] with x hx h1 h2 hxF
    rw [hx,h1,h2,max_eq_left (hn x (hF hxF))]
  rw [← hAu]
  refine w1p0Submodule_subset_of_isClosed
    ((w1p0Submodule volume F 2).isClosed.preimage hA) ?_ hu
  intro φ
  let p := W1p.ofTestFunctionₗ volume Ω 2 φ
  have hfin : volume (F : Set (X d)) ≠ ∞ := (hb.subset hF).measure_lt_top.ne
  apply W1p.posPart_mem_of_forall_posPartAbove_mem ENNReal.ofNat_ne_top hfin
    (w1p0Submodule volume F 2).isClosed
  intro k hk
  let K := tsupport (φ : X d → ℝ) ∩ f ⁻¹' Ici k
  have hK : IsCompact K :=
    φ.hasCompactSupport.of_isClosed_subset
      ((hc.mono φ.tsupport_subset).preimage_isClosed_of_isClosed
        φ.hasCompactSupport.isClosed isClosed_Ici) inter_subset_left
  have hkF : K ⊆ (F : Set (X d)) := by
    rintro x ⟨hx,hxk⟩
    by_contra hxF
    exact hk.not_ge ((mem_Ici.mp hxk).trans (hs x (φ.tsupport_subset hx) hxF).le)
  refine W1p.mem_w1p0Submodule_of_isCompact ENNReal.ofNat_ne_top hK hkF ?_
  have he : W1p.value (p - pos (p-u)) =ᵐ[volume.restrict (Ω : Set (X d))]
      fun x => φ x - max (φ x - f x) 0 := by
    filter_upwards [W1p.value_sub_ae p (pos (p-u)), pos_rep (p-u), W1p.value_sub_ae p u,
      W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := 2) φ, hr] with x h1 h2 h3 h4 h5
    simp only [p] at *
    simp only [h1,Pi.sub_apply,h2,h3,h4,h5]
  filter_upwards [W1p.value_posPartAbove_ae ENNReal.ofNat_ne_top hk.le
      (W1p.restrictL hF (p - pos (p-u))), W1p.value_restrictL_ae hF (p - pos (p-u)),
    he.filter_mono (ae_mono (Measure.restrict_mono hF le_rfl))] with x h1 h2 h3 hx
  rw [h1,h2,h3]
  apply max_eq_right
  by_cases hp : x ∈ tsupport (φ : X d → ℝ)
  · have hf : f x < k := not_le.mp fun hh => hx ⟨hp,hh⟩
    linarith [le_max_left (φ x - f x) 0]
  · rw [image_eq_zero_of_notMem_tsupport hp]
    linarith [le_max_right (0 - f x) 0]


/-- Scalar lattice comparison on a cut domain. No regularity of either
boundary is needed for the positive part to be an admissible test. -/
theorem positive_test (hF : F ≤ Ω) (hb : IsBounded (Ω : Set (X d)))
    (u : Dom Ω) (B : Sob Ω) (z : Dom F) {f b : X d → ℝ}
    (hu : W1p.value (u : Sob Ω) =ᵐ[volume.restrict (Ω : Set (X d))] f)
    (hB : W1p.value B =ᵐ[volume.restrict (Ω : Set (X d))] b)
    (hc : ContinuousOn f Ω) (hc' : Continuous b)
    (hn : ∀ x, 0 ≤ b x) (hs : ∀ x ∈ Ω, x ∉ F → f x ≤ b x) :
    ∃ w : Dom F, (W1p0.extendByZeroL hF w : Sob Ω) =
      pos (((u - W1p0.extendByZeroL hF z : Dom Ω) : Sob Ω) - B) := by
  let a := (u : Sob Ω) - B
  let q := pos a
  have ha : W1p.value a =ᵐ[volume.restrict (Ω : Set (X d))] fun x => f x - b x := by
    filter_upwards [W1p.value_sub_ae (u : Sob Ω) B,hu,hB] with x h1 h2 h3
    simp only [a,h1,Pi.sub_apply,h2,h3]
  have hq : W1p.value q =ᵐ[volume.restrict (Ω : Set (X d))] fun x => max (f x - b x) 0 := by
    filter_upwards [pos_rep a,ha] with x h1 h2
    rw [show q = pos a from rfl,h1,h2]
  have hq0 : q ∈ w1p0Submodule volume Ω 2 :=
    W1p.posPart_sub_mem_w1p0Submodule ENNReal.ofNat_ne_top u.property
      (hB.mono fun x hx => hx.symm ▸ hn x)
  have hqF := restrict_zero hF hb q hq0 hq ((hc.sub hc'.continuousOn).sup continuousOn_const)
    (fun x _ => le_max_right _ _) (fun x hx hx' => max_eq_right (sub_nonpos.mpr (hs x hx hx')))
  have hle : W1p.value (W1p.restrictL hF a) ≤ᵐ[volume.restrict (F : Set (X d))]
      W1p.value (W1p.restrictL hF q) := by
    filter_upwards [W1p.value_restrictL_ae hF a,W1p.value_restrictL_ae hF q,
      (pos_rep a).filter_mono (ae_mono (Measure.restrict_mono hF le_rfl))] with x h1 h2 h3
    rw [h1,h2,show q = pos a from rfl,h3]
    exact le_max_left _ _
  let w : Dom F := ⟨pos (W1p.restrictL hF a - (z : Sob F)),
    W1p.posPart_sub_mem_w1p0Submodule_of_le ENNReal.ofNat_ne_top
      ((w1p0Submodule volume F 2).toSubmodule.sub_mem z.property hqF) hle⟩
  refine ⟨w,?_⟩
  have eq : (((u - W1p0.extendByZeroL hF z : Dom Ω) : Sob Ω) - B) =
      a - (W1p0.extendByZeroL hF z : Sob Ω) := by
    change (u : Sob Ω) - _ - B = _
    exact sub_right_comm _ _ _
  rw [eq]
  apply W1p.ext_value
  apply Lp.ext
  have hv : W1p.value (w : Sob F) =ᵐ[volume.restrict (F : Set (X d))]
      fun x => max (f x - b x - W1p.value (z : Sob F) x) 0 := by
    filter_upwards [pos_rep (W1p.restrictL hF a - (z : Sob F)),
      W1p.value_sub_ae (W1p.restrictL hF a) (z : Sob F), W1p.value_restrictL_ae hF a,
      ha.filter_mono (ae_mono (Measure.restrict_mono hF le_rfl))] with x h1 h2 h3 h4
    exact h1.trans (by rw [h2,Pi.sub_apply,h3,h4])
  filter_upwards [W1p0.value_extendByZeroL_ae hF w,
    pos_rep (a - (W1p0.extendByZeroL hF z : Sob Ω)),
    W1p.value_sub_ae a (W1p0.extendByZeroL hF z : Sob Ω),
    W1p0.value_extendByZeroL_ae hF z,ha,ae_restrict_mem Ω.isOpen.measurableSet,
    ((ae_restrict_iff' F.isOpen.measurableSet).mp hv).filter_mono
      (ae_mono Measure.restrict_le_self)] with x hw hp hd hz hx hxΩ hfv
  rw [hw,hp,hd,Pi.sub_apply,hz,hx]
  by_cases hxF : x ∈ F
  · rw [indicator_of_mem hxF,indicator_of_mem hxF,hfv hxF]
  · rw [indicator_of_notMem hxF,indicator_of_notMem hxF,sub_zero,
      max_eq_right (sub_nonpos.mpr (hs x hxΩ hxF))]
theorem transfer_integral {μ : Measure (X d)} (L : HilbertOn U ≃ₗᵢ[ℝ] Lp ℝ 2 μ)
    (hL : ∀ f x, L f x = f x) (a : ℝ) (b : HilbertOn U) (v : Lp ℝ 2 μ) :
    (∫ x, (a • b : HilbertOn U) x * v x ∂μ) = a * ⟪L b,v⟫_ℝ := by
  rw [← real_inner_smul_left, ← map_smul L, L2.inner_def]
  exact integral_congr_ae (Eventually.of_forall fun x => by dsimp only; rw [hL,Real.inner_apply,mul_comm])

/-- Transfer smooth representatives, the complete orthonormal system and
the weak equation together to the Euclidean Sobolev space. -/
theorem lift_modes {h : RegularData U} (M : Modes h) :
    ∃ (v : ℕ → Dom h.opens) (J : Dom h.opens →L[ℝ] HilbertOn U),
      (∀ i, J (v i) = M.b i) ∧ (∀ w, ‖J w‖ = ‖valL h.opens w‖) ∧
      (∀ i, (valL h.opens (v i) : X d → ℝ) =ᵐ[volume.restrict U] M.φ i) ∧
      (∀ i w, ⟪gradL h.opens (v i), gradL h.opens w⟫_ℝ =
        eigenvalue U i * ⟪valL h.opens (v i), valL h.opens w⟫_ℝ) ∧
      ∀ x y, ⟪J x,J y⟫_ℝ = ⟪valL h.opens x,valL h.opens y⟫_ℝ := by
  have hm : baseMeasure U = volume.restrict (h.opens : Set (X d)) := by
    change baseMeasure U = volume.restrict U
    rw [baseMeasure, flat_volume]
  obtain ⟨L,hL⟩ := transfer_L2 hm
  choose v hv hw using fun i => exists_W1p0_of_weak_equation h (M.u i)
    (eigenvalue U i • M.b i) (fun w => by erw [M.weak, real_inner_smul_left])
  have hval (i) : valL h.opens (v i) = L (M.b i) := by
    apply Lp.ext
    filter_upwards [hv i] with x hx
    rw [M.values] at hx
    exact hx.trans (hL _ x).symm
  refine ⟨v,L.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp (valL h.opens),?_,
    fun w => L.symm.norm_map _, ?_, ?_, fun x y => L.symm.inner_map_map _ _⟩
  · intro i
    change L.symm (valL h.opens (v i)) = _
    rw [hval,L.symm_apply_apply]
  · intro i
    rw [hval]
    filter_upwards [(M.represents i).filter_mono (ae_mono hm.ge)] with x hx
    exact (hL _ x).trans hx
  intro i w
  refine (hw i w).trans ?_
  rw [hval]
  exact transfer_integral L hL _ _ _


theorem above_count {h : RegularData U} (E : ℝ) :
    E ≤ eigenvalue U (HeatDomain.count U E) := by
  let n := HeatDomain.count U E
  by_contra! hh
  have hle : Iic n ⊆ {i | eigenvalue U i ≤ E} := by
    intro i hi
    exact (eigenvalue_monotone h.dim h.isOpen h.nonempty (mem_Iic.mp hi)).trans hh.le
  have hi := Set.ncard_le_ncard hle (finite_band h E)
  rw [Set.ncard_Iic_nat] at hi
  have he : n = {i | eigenvalue U i ≤ E}.ncard := by
    rw [show n = HeatDomain.count U E by rfl, HeatDomain.count, ite_eq_right h.nonempty.ne_empty]
  omega

theorem high_map (hd : 1 ≤ d) (hb : IsBounded (F : Set (X d))) (E : ℝ) :
    ∃ T : Dom F →ₗ[ℝ] (Fin (HeatDomain.count (F : Set (X d)) E) → ℝ),
      ∀ w, T w = 0 → E * ‖valL F w‖^2 ≤ ‖gradL F w‖^2 := by
  rcases Set.eq_empty_or_nonempty (F : Set (X d)) with hem|hne
  · refine ⟨0, fun w _ => ?_⟩
    have hv : valL F w = 0 := by
      apply Lp.ext
      filter_upwards [ae_restrict_mem F.isOpen.measurableSet] with x hx
      exact (hem.subset hx).elim
    rw [hv, norm_zero,zero_pow two_ne_zero,mul_zero]
    exact sq_nonneg _
  have h : RegularData (F : Set (X d)) := ⟨hd,F.isOpen,hb,hne⟩
  obtain ⟨M⟩ := modes_exist h
  obtain ⟨v,J,hJ,hn,_,hw,hi⟩ := lift_modes M
  let n := HeatDomain.count (F : Set (X d)) E
  let T : Dom F →ₗ[ℝ] (Fin n → ℝ) :=
    LinearMap.pi (fun i => (innerSL ℝ (M.b i)).toLinearMap.comp J.toLinearMap)
  let B : Dom F →L[ℝ] Dom F →L[ℝ] ℝ := (innerSL ℝ).bilinearComp (gradL F) (gradL F)
  refine ⟨T,fun w hTw => ?_⟩
  have hwe (i) (u : Dom F) : B (v i) u = eigenvalue (F : Set (X d)) i * ⟪M.b i,J u⟫_ℝ := by
    erw [← hJ i, hi]; exact hw i u
  have hh := eig_mul_norm_sq_le_form_of_orthogonal (J := J) (B := B)
    (fun x y => real_inner_comm (gradL F y) (gradL F x))
    (fun a => (real_inner_self_nonneg (x := gradL F a)))
    (eigenvalue_monotone hd F.isOpen hne) hJ hwe n w
      (fun i hi => congrFun hTw ⟨i,hi⟩)
  erw [hn w] at hh
  refine (mul_le_mul_of_nonneg_right (above_count (h := h) E) (sq_nonneg ‖valL F w‖)).trans
    (hh.trans ?_)
  exact (real_inner_self_eq_norm_sq (gradL F w)).le

structure WeakBasis {h : RegularData U} (M : Modes h) (v : ℕ → Dom h.opens) : Prop where
  ortho : Orthonormal ℝ (fun i => valL h.opens (v i))
  smoothRep : ∀ i, (valL h.opens (v i) : X d → ℝ) =ᵐ[volume.restrict U] M.φ i
  weak : ∀ i w, ⟪gradL h.opens (v i),gradL h.opens w⟫_ℝ =
    eigenvalue U i * ⟪valL h.opens (v i),valL h.opens w⟫_ℝ

theorem weak_basis {h : RegularData U} (M : Modes h) :
    ∃ v : ℕ → Dom h.opens, WeakBasis M v := by
  obtain ⟨v,J,hJ,hn,hr,hw,hi⟩ := lift_modes M
  refine ⟨v,⟨⟨fun i => ?_,fun {i j} hij => ?_⟩, hr, hw⟩⟩
  · rw [← hn,hJ,M.b.orthonormal.1]
  · dsimp only; rw [← hi,hJ,hJ,M.b.orthonormal.2 hij]

theorem retention {h : RegularData U} {M : Modes h} {v : ℕ → Dom h.opens}
    (hw : WeakBasis M v) (hF : F ≤ h.opens) (ht : t*k^2 = 1) (ht0 : 0 < t)
    (z : ℕ → Dom F) {ζ : ℝ} (hζ : 0 < ζ) (hζ' : ζ < 1/2) :
    ζ * (N U (k^2) - N (F : Set (X d)) ((1+ζ)^2 * k^2)) ≤
      ∑ i ∈ band h (k^2), shifted h.opens t (v i - W1p0.extendByZeroL hF (z i))
        (v i - W1p0.extendByZeroL hF (z i)) := by
  let S := band h (k^2)
  let E := (1+ζ)^2 * k^2
  obtain ⟨T,hT⟩ := high_map h.dim (h.bounded.subset hF) E
  have hlow (w : Dom F) (he : T w = 0) :
      (1+ζ)^2 * ‖valL h.opens (W1p0.extendByZeroL hF w)‖^2 ≤
        t * ‖gradL h.opens (W1p0.extendByZeroL hF w)‖^2 := by
    change (1+ζ)^2 * ‖W1p.value (W1p0.extendByZeroL hF w : W1p volume h.opens 2)‖^2 ≤
      t * ‖W1p.gradient (W1p0.extendByZeroL hF w : W1p volume h.opens 2)‖^2
    rw [W1p0.norm_value_extendByZeroL,W1p0.norm_gradient_extendByZeroL]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (hT w he) ht0.le)
    change _ = t * ((1+ζ)^2 * k^2 * ‖W1p.value (w : W1p volume F 2)‖^2)
    rw [← mul_assoc, mul_left_comm t, ht, mul_one]
  have heig (i : S) : 0 ≤ eigenvalue U i ∧ t * eigenvalue U i ≤ 1 :=
    ⟨eigenvalue_nonneg h.dim h.isOpen h.nonempty i,
      (mul_le_mul_of_nonneg_left (mem_band.mp i.property) ht0.le).trans ht.le⟩
  have hi := trial_count (valL h.opens).toLinearMap (gradL h.opens).toLinearMap
    (fun i : S => v i) (hw.ortho.comp _ Subtype.val_injective)
    (fun i => eigenvalue U i) heig ht0 (fun i => hw.weak i)
    (fun i => z i) (W1p0.extendByZeroL hF).toLinearMap T hζ hζ' hlow
  rw [count_band h, ← Finset.sum_attach]
  simpa only [S,E,shifted_self,N,Fintype.card_coe,Fintype.card_fin,Finset.attach_eq_univ,
    ContinuousLinearMap.coe_coe] using hi


def pairForm (Ω : Opens (X d)) (t : ℝ) : Sob Ω →L[ℝ] Sob Ω →L[ℝ] ℝ :=
  formOn W1p.value W1p.gradient t

theorem pair_apply (t : ℝ) (u v : Sob Ω) : pairForm Ω t u v =
    ⟪W1p.value u,W1p.value v⟫_ℝ + t * ⟪W1p.gradient u,W1p.gradient v⟫_ℝ := rfl

/-- Positive-part orthogonality, including the zero level set. -/
theorem pair_pos (u : Sob Ω) (t : ℝ) :
    pairForm Ω t u (pos u) =
      ‖W1p.value (pos u)‖^2 + t * ‖W1p.gradient (pos u)‖^2 := by
  rw [pair_apply,← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq]
  congr 1
  · rw [L2.inner_def,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [pos_rep u] with x hx
    rw [hx]
    rcases le_total 0 (W1p.value u x) with h|h
    · rw [max_eq_left h]
    · rw [max_eq_right h,inner_zero_right,inner_zero_right]
  · congr 1
    rw [L2.inner_def,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [W1p.gradient_posPart_ae ENNReal.ofNat_ne_top u] with x hx
    unfold pos
    rw [hx]
    by_cases h : 0 < W1p.value u x
    · rw [indicator_of_mem h]
    · rw [indicator_of_notMem h,inner_zero_right,inner_zero_right]

def Harmonic (Ω : Opens (X d)) (t : ℝ) (b : X d → ℝ) : Prop :=
  ∃ B : Sob Ω, W1p.value B =ᵐ[volume.restrict (Ω : Set (X d))] b ∧
    ∀ w : Dom Ω, pairForm Ω t B (w : Sob Ω) = 0

theorem comparison (hF : F ≤ Ω) (hb : IsBounded (Ω : Set (X d))) (ht : 0 ≤ t)
    (u : Dom Ω) (z : Dom F) {f b : X d → ℝ}
    (hu : W1p.value (u : Sob Ω) =ᵐ[volume.restrict (Ω : Set (X d))] f)
    (hc : ContinuousOn f Ω) (hc' : Continuous b)
    (hn : ∀ x, 0 ≤ b x) (hs : ∀ x ∈ Ω, x ∉ F → f x ≤ b x)
    (hh : Harmonic Ω t b)
    (he : ∀ w : Dom F, shifted Ω t (u - W1p0.extendByZeroL hF z)
      (W1p0.extendByZeroL hF w) = 0) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (X d)), valL Ω (u - W1p0.extendByZeroL hF z) x ≤ b x := by
  obtain ⟨B,hB,hweak⟩ := hh
  obtain ⟨w,hw⟩ := positive_test hF hb u B z hu hB hc hc' hn hs
  let e : Dom Ω := u - W1p0.extendByZeroL hF z
  let a := (e : Sob Ω) - B
  have hz : pairForm Ω t a (pos a) = 0 := by
    have hw' : (W1p0.extendByZeroL hF w : Sob Ω) = pos a := hw
    rw [← hw']
    unfold a
    rw [map_sub]
    change shifted Ω t e (W1p0.extendByZeroL hF w) -
      pairForm Ω t B (W1p0.extendByZeroL hF w : Sob Ω) = 0
    rw [hweak, show shifted Ω t e (W1p0.extendByZeroL hF w) = 0 from he w,sub_zero]
  rw [pair_pos] at hz
  have hv : W1p.value (pos a) = 0 := by
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp
      (le_antisymm (by linarith [mul_nonneg ht (sq_nonneg ‖W1p.gradient (pos a)‖)])
        (sq_nonneg _)))
  filter_upwards [pos_rep a, W1p.value_sub_ae (e : Sob Ω) B, hB,
    (Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set (X d))))] with x h1 h2 h3 h4
  rw [hv,h4,Pi.zero_apply] at h1
  change W1p.value (e : Sob Ω) x ≤ b x
  unfold a at h1
  rw [h2,Pi.sub_apply,h3] at h1
  exact sub_nonpos.mp ((le_max_left _ _).trans h1.ge)

end Packing.Extraction
