-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - The Fourier shell estimates for nested domains in Section 2.
module
public import Packing.Shell.Domain

@[expose] public noncomputable section
open MeasureTheory Set Module
open scoped InnerProductSpace
namespace Packing.Shell
variable {d : ℕ} {t : ℝ}

open HeatDomain Filter
open scoped Topology ComplexConjugate ENNReal ContDiff
variable {S F : Set (X d)}

def cvec (g : Trial d) : Trial d := WithLp.toLp 2 fun i => conj (g i)

theorem cvec_norm (g : Trial d) : ‖cvec g‖ = ‖g‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
    PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  simp [cvec]

def modGrad (φ : X d → ℝ) (x : X d) : Trial d :=
  WithLp.toLp 2 fun i => (fderiv ℝ φ x (EuclideanSpace.single i 1) : ℂ)

theorem mod_real {φ : X d → ℝ} (hφ : ContDiff ℝ ∞ φ) (u : testFunctions F) :
    ∃ v : testFunctions F, (∀ x, v.val x = φ x * u.val x) ∧
    ∀ x, realGrad v x = (φ x : ℂ) • cvec (realGrad u x) +
      conj (u.val x : ℂ) • modGrad φ x := by
  refine ⟨⟨φ * u.val, hφ.mul u.property.1,u.property.2.1.mul_left,
    tsupport_mul_subset_right.trans u.property.2.2⟩, fun _ => rfl, ?_⟩
  intro x
  ext i
  simp [realGrad, cvec, modGrad, fderiv_mul (hφ.differentiable (by simp) x)
    (u.property.1.differentiable (by simp) x)]

theorem mod_exists (hs : IsOpen S) (hb : Bornology.IsBounded S)
    {φ : X d → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ∃ T : Pair S → Pair S, Continuous T ∧ ∀ z,
      (∀ᵐ x ∂volume.restrict S, (T z).1 x = (φ x : ℂ) * conj (z.1 x)) ∧
      (∀ᵐ x ∂volume.restrict S, (T z).2 x =
        (φ x : ℂ) • cvec (z.2 x) + conj (z.1 x) • modGrad φ x) := by
  have h₁ := hφ.continuous
  have h₂ : Continuous (modGrad φ) := by
    have h := hφ.continuous_fderiv (by simp)
    unfold modGrad
    fun_prop
  obtain ⟨A,hA,h₃⟩ := (hb.isCompact_closure.image h₁).isBounded.exists_pos_norm_le
  obtain ⟨B,hB,h₄⟩ := (hb.isCompact_closure.image h₂).isBounded.exists_pos_norm_le
  obtain ⟨a,ha,hea⟩ := coeff_lp (fun x (y : ℂ) => (φ x : ℂ) * conj y)
    (by unfold Function.uncurry; fun_prop) (by intros; simp [mul_sub]) A hA.le S hs
    (fun x hx y => by
      rw [norm_mul, Complex.norm_real, Complex.norm_conj]
      exact mul_le_mul_of_nonneg_right (h₃ _ ⟨x,subset_closure hx,rfl⟩) (norm_nonneg _))
  obtain ⟨b,hb',heb⟩ := coeff_lp (fun x (y : Trial d) => (φ x : ℂ) • cvec y)
    (by unfold Function.uncurry cvec; fun_prop)
    (by intro x y z; ext i; simp [cvec,mul_sub]) A hA.le S hs
    (fun x hx y => by
      rw [norm_smul, Complex.norm_real,cvec_norm]
      exact mul_le_mul_of_nonneg_right (h₃ _ ⟨x,subset_closure hx,rfl⟩) (norm_nonneg _))
  obtain ⟨c,hc,hec⟩ := coeff_lp (fun x (y : ℂ) => conj y • modGrad φ x)
    (by unfold Function.uncurry; fun_prop) (by intros; simp [sub_smul]) B hB.le S hs
    (fun x hx y => by
      rw [norm_smul,Complex.norm_conj,mul_comm]
      exact mul_le_mul_of_nonneg_right (h₄ _ ⟨x,subset_closure hx,rfl⟩) (norm_nonneg _))
  refine ⟨fun z => (a z.1,b z.2+c z.1),by fun_prop,fun z => ⟨hea _,?_⟩⟩
  filter_upwards [Lp.coeFn_add (b z.2) (c z.1),heb z.2,hec z.1] with x hx hy hz
  rw [hx,Pi.add_apply,hy,hz]


theorem mod_graph_real (hs : IsOpen S) (hb : Bornology.IsBounded S)
    {φ : X d → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {z : Pair S} (hz : z ∈ graph F S) :
    ∃ w ∈ graph F S, ∀ᵐ x ∂volume.restrict S, (w : Pair S).1 x =
      (φ x : ℂ) * conj (z.1 x) := by
  obtain ⟨T,hT,h⟩ := mod_exists hs hb hφ
  refine ⟨T z, ?_,(h z).1⟩
  have hp (u : testFunctions F) : T (pairOf F S u) ∈ graph F S := by
    obtain ⟨v,hv,hg⟩ := mod_real hφ u
    have he : T (pairOf F S u) = pairOf F S v := by
      apply Prod.ext
      · apply Lp.ext
        filter_upwards [(h (pairOf F S u)).1, value_ae S u,value_ae S v] with x ha hx hy
        rw [ha]
        simp [pairOf,hx,hy,hv]
      apply Lp.ext
      filter_upwards [(h (pairOf F S u)).2, grad_ae S u,value_ae S u,grad_ae S v]
        with x ha hx hy hz
      rw [ha]
      simp [pairOf,hx,hy,hz,hg]
    rw [he]
    exact pair_mem S v
  have hadd (y z : Pair S) : T (y+z) = T y + T z := by
    apply Prod.ext
    · apply Lp.ext
      filter_upwards [(h (y+z)).1,(h y).1,(h z).1,Lp.coeFn_add y.1 z.1,
        Lp.coeFn_add (T y).1 (T z).1] with x ha hb hc hx hy
      rw [ha]
      simp only [Prod.fst_add,hx,hy,Pi.add_apply,hb,hc,map_add,mul_add]
    apply Lp.ext
    filter_upwards [(h (y+z)).2,(h y).2,(h z).2,Lp.coeFn_add y.1 z.1,Lp.coeFn_add y.2 z.2,
      Lp.coeFn_add (T y).2 (T z).2] with x ha hb hc hx hy hxy
    rw [ha]
    ext i
    simp only [Prod.fst_add,Prod.snd_add,hx,hy,hxy,Pi.add_apply,hb,hc]
    simp [cvec]
    ring
  have hsmul (c : ℂ) (z : Pair S) : T (c • z) = conj c • T z := by
    apply Prod.ext
    · apply Lp.ext
      filter_upwards [(h (c • z)).1,(h z).1,Lp.coeFn_smul c z.1,
        Lp.coeFn_smul (conj c) (T z).1] with x ha hb hx hy
      rw [ha]
      simp [hx,hy,hb]
      ring
    apply Lp.ext
    filter_upwards [(h (c • z)).2,(h z).2,Lp.coeFn_smul c z.1,Lp.coeFn_smul c z.2,
      Lp.coeFn_smul (conj c) (T z).2] with x ha hb hx hy hxy
    rw [ha]
    ext i
    simp [hx,hy,hxy,hb,cvec]
    ring
  refine graph_induction (C := fun z => T z ∈ graph F S)
    ((show IsClosed ((graph F S) : Set (Pair S)) from isClosed_closure).preimage hT)
    hp ?_ ?_ z hz
  · intro x y hx hy
    rw [hadd]
    exact Submodule.add_mem _ hx hy
  intro c x hx
  rw [hsmul]
  exact Submodule.smul_mem _ _ hx

theorem mod_graph (hs : IsOpen S) (hb : Bornology.IsBounded S)
    {z : Pair S} (hz : z ∈ graph F S) (p : X d) :
    ∃ w ∈ graph F S, (⇑(w : Pair S).1) =ᵐ[volume.restrict S]
      fun x => plane p x * conj (z.1 x) := by
  have h : ContDiff ℝ ∞ (plane p) := by
    have he : ContDiff ℝ ∞ (fun x => (⟪p,x⟫_ℝ : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (innerSL ℝ p).contDiff
    unfold plane
    fun_prop
  obtain ⟨a,ha,hA⟩ := mod_graph_real hs hb (Complex.reCLM.contDiff.comp h) hz
  obtain ⟨b,hb',hB⟩ := mod_graph_real hs hb (Complex.imCLM.contDiff.comp h) hz
  refine ⟨a + Complex.I • b, (graph F S).add_mem ha ((graph F S).smul_mem _ hb'), ?_⟩
  filter_upwards [hA,hB,Lp.coeFn_add a.1 (Complex.I • b.1),Lp.coeFn_smul Complex.I b.1]
    with x hx hy hxy hz
  simp only [Prod.fst_add, Prod.smul_fst, hxy, Pi.add_apply, hz, Pi.smul_apply, hx, hy]
  simp only [Function.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply,smul_eq_mul]
  linear_combination conj (z.1 x) * (Complex.re_add_im (plane p x))

theorem torsion_modes (hd : 2 ≤ d) (hf : IsOpen F) (hbf : Bornology.IsBounded F)
    (hs : IsOpen S) (hb : Bornology.IsBounded S) (hfs : F ⊆ S) (t : ℝ) :
    ∃ M : DomainModes F S t, DirichletTests M := by
  obtain ⟨M,hm⟩ := domain_modes hd hf hbf hs hb hfs t
  refine ⟨M,fun v p => ?_⟩
  obtain ⟨g,hg⟩ := hm v
  obtain ⟨w,hw,he⟩ := mod_graph hs hb hg p
  have hx : S.indicator (⇑w.1) =ᵐ[volume] tested S (M.first v) p := by
    filter_upwards [(ae_restrict_iff' hs.measurableSet).mp he] with x h
    by_cases hx : x ∈ S
    · simp [tested,hx,h hx]
    simp [tested,hx]
  refine ⟨S.indicator (⇑w.2), w.2, ?_,?_,?_⟩
  · obtain ⟨h₁,h₂,ht⟩ := graph_grad hs hb hfs hw
    refine ⟨h₁,h₂,fun φ hφ => (ht φ hφ).trans (congrArg Neg.neg ?_)⟩
    exact integral_congr_ae (hx.mono fun x h => by dsimp only; rw [h])
  · filter_upwards [ae_restrict_mem hs.measurableSet] with x h using (indicator_of_mem h _).symm
  rw [← integral_congr_ae hx, integral_indicator hs.measurableSet]
  exact graph_to_tests hb hfs hw

end Packing.Shell
