-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Packing.Core
public import Packing.PhaseCosts.Balance

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
namespace Packing.PhaseCosts
open Classical Stability GramFactor Stability.Fourier Stability.Diagonal
variable {d : ℕ} {R τ M l : ℝ} {κ : Cutoffs} {f U : X d → ℝ}

variable {S : Finset (Stability.Lattice d)} {T : Modeset d}

variable {F G : X (d+1) → ℝ} {n : ℕ} {h δ : ℝ} {D : Disk d R τ}


open Metric Matrix

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

theorem cont_column (x : E →ₗ[ℂ] Coeff d) (p : Stability.Lattice (d+1)) :
    Continuous (fun v => x v p) :=
  ((LinearMap.proj p).comp x).continuous_of_finiteDimensional

theorem cont_field (hr : 0 < R) (hf : Potential (cube (d+1) R) F M)
    (x : E →ₗ[ℂ] Coeff d) (p : X (d+1) → ℝ) (T : Modeset d) :
    Continuous (fun v => Stability.average R
      (fun y => F y * ‖poly R p (embed T (x v)) y‖^2)) := by
  obtain ⟨n,Y,hY⟩ := weighted_coordinates T hr zero_le_one hf p
  simp only [one_mul] at hY
  simp_rw [← hY]
  exact ((push T Y).comp x).continuous_of_finiteDimensional.norm.pow 2

theorem cont_inside (hr : 0 < R) (hf : Potential (cube (d+1) R) F 1)
    (hu : Potential (cube (d+1) R) G M) (x : E →ₗ[ℂ] Coeff d)
    (T : Modeset d) (κ : Cutoffs) (l : ℝ) :
    Continuous (fun v => inside κ R l F G T (x v)) := by
  have hc : Continuous (fun v => form T (dispersion R) (x v)) :=
    continuous_finsetSum _ fun p _ => continuous_const.mul ((cont_column x p).norm.pow 2)
  exact (hc.add (continuous_const.mul (cont_field hr (smoothing κ hr hf).1 x
    (fun w => κ.P (‖transverse w‖^2)) T))).sub
      (continuous_const.mul (cont_field hr hu x (fun _ => 1) T))

theorem uniform_oscillation [ProperSpace E] (R : ℝ) (T : Modeset d)
    (q : S → ℝ) (x : E →ₗ[ℂ] Coeff d) (hd : 0 < δ) :
    ∃ r : ℝ, 0 < r ∧ ∀ h : ℝ, h ≤ r → ∀ v : E, ‖v‖ = 1 →
      Oscillation R h δ (intensity R T q (x v)) := by
  let J := (sphere (0:E) 1) ×ˢ (Icc 0 R ×ˢ closure (cube d R))
  have hJ : IsCompact J :=
    (isCompact_sphere _ _).prod (isCompact_Icc.prod (cube_bounded _ _).isCompact_closure)
  let φ := fun w : E × ℝ × X d => intensity R T q (x w.1) w.2.1 w.2.2
  have hc : Continuous φ := by
    have hx (p) : Continuous (fun w : E × ℝ × X d => x w.1 p) :=
      (cont_column x p).comp continuous_fst
    unfold φ intensity synth
    simp_rw [lineMap_apply]
    refine Continuous.pow (Continuous.norm (continuous_finsetSum _ fun i _ =>
      Continuous.mul (continuous_const.mul ?_) ((character_continuous R i.val).comp
        (continuous_snd.comp continuous_snd)))) 2
    exact continuous_finsetSum _ fun p _ => Continuous.mul
      ((show Continuous (pulse R p) from continuous_iff_continuousAt.mpr
        fun t => (pulse_deriv R p t).continuousAt).comp (continuous_fst.comp continuous_snd))
      (hx p)
  obtain ⟨r,hr,h⟩ := Metric.uniformContinuousOn_iff_le.mp
    (hJ.uniformContinuousOn_of_continuous hc.continuousOn) δ hd
  refine ⟨r,hr,?_⟩
  intro h' hh v hv t ht s hs hts y hy
  have hv' : v ∈ sphere (0:E) 1 := by simpa [mem_sphere] using hv
  have he := h (v,t,y) ⟨hv',ht,subset_closure hy⟩ (v,s,y) ⟨hv',hs,subset_closure hy⟩
  rw [Real.dist_eq] at he
  apply he
  rw [Prod.dist_eq,Prod.dist_eq,dist_self,dist_self,Real.dist_eq]
  exact max_le hr.le (max_le (hts.trans hh) hr.le)

omit [NormedSpace ℂ E] [FiniteDimensional ℂ E] in
theorem strict_margin [ProperSpace E] {a : E → ℝ} (ha : Continuous a)
    (h : ∀ v, v ≠ 0 → a v < 0) (B : ℝ) (hB : 0 ≤ B) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ v, ‖v‖ = 1 → a v + δ * B < 0 := by
  by_cases hne : (sphere (0:E) 1).Nonempty
  · obtain ⟨u,hu,hmax⟩ := (isCompact_sphere (0:E) 1).exists_isMaxOn hne ha.continuousOn
    have hn : a u < 0 := h u (by intro he; simp [he] at hu)
    have hp : 0 < B + 1 := by positivity
    let δ := -a u / (B+1)
    have hd : 0 < δ := div_pos (neg_pos.mpr hn) hp
    have he : δ * (B+1) = -a u := div_mul_cancel₀ _ hp.ne'
    refine ⟨δ,hd,?_⟩
    intro v hv
    have hle : a v ≤ a u := hmax (by simpa [mem_sphere] using hv)
    linarith
  · exact ⟨1,one_pos,fun v hv => (hne ⟨v,by simpa [mem_sphere] using hv⟩).elim⟩

end

theorem step_smul {ι E : Type} [Fintype ι] [AddCommGroup E] [Module ℂ E]
    (Z : Paths ι E R) (h : ℝ) (n : ℕ) (A : ℕ → Mat ι) (c : ℂ) (v : E) :
    stepForm Z h n A (c • v) = ‖c‖^2 * stepForm Z h n A v := by
  unfold stepForm
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  have he (u : ι → ℂ) : quad (A j) (c • u) = ‖c‖^2 * quad (A j) u := by
    rw [quad,star_smul,Matrix.mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,
      smul_eq_mul,← mul_assoc]
    have hcc : star c * c = ((‖c‖^2:ℝ) : ℂ) := by
      rw [Complex.ofReal_pow]
      exact (RCLike.inner_apply' c c).symm.trans (inner_self_eq_norm_sq_to_K _)
    rw [hcc,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    rfl
  simp only [map_smul,Pi.smul_apply,he,norm_smul,mul_pow,mul_sub,Finset.mul_sum]

end Packing.PhaseCosts
