-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Packing.Core
public import Packing.PhaseCosts.Grid

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
namespace Packing.PhaseCosts
open Classical Stability GramFactor Stability.Fourier Stability.Diagonal
variable {d : ℕ} {R τ M l : ℝ} {κ : Cutoffs} {f U : X d → ℝ}

variable {S : Finset (Stability.Lattice d)} {T : Modeset d}

theorem one_integral {a : ℝ → ℝ} (hr : 0 < R) (ha : Continuous a) :
    (∫ t, a t ∂line R) = ∫ y, a (y 0) ∂cell 1 R := by
  have hi : Integrable (fun y : X 1 => a (y 0)) (cell 1 R) := integrable_cell (by fun_prop)
  have he := integral_packed (d := 0) hi
  have hvol : volume.real (cube 0 R) = 1 := by
    simpa only [pow_zero] using! cube_vol 0 hr
  simpa only [cell,pack_first,setIntegral_const,smul_eq_mul,hvol,one_mul] using he

theorem pulse_character (R : ℝ) (p : Stability.Lattice (d+1)) (y : X 1) :
    pulse R p (y 0) = character R (headMode p) y := by
  simp [pulse,character,PiLp.inner_apply,headMode,wave]
  ring

def fiber (T : Modeset d) (i : Stability.Lattice d) := T.filter fun p => tailMode p = i

theorem fiber_sum {A : Type} [AddCommMonoid A] (hT : ∀ p ∈ T, tailMode p ∈ S)
    (a : Stability.Lattice (d+1) → A) :
    (∑ i : S, ∑ p ∈ fiber T i.val, a p) = ∑ p ∈ T, a p := by
  change (∑ i ∈ S.attach, ∑ p ∈ fiber T i.val, a p) = _
  rw [Finset.sum_attach S (fun i => ∑ p ∈ fiber T i, a p)]
  exact Finset.sum_fiberwise_of_maps_to hT a

theorem fiber_energy (hr : 0 < R) (T : Modeset d)
    (x : Coeff d) (i : Stability.Lattice d) :
    (∫ t, ‖∑ p ∈ fiber T i, pulse R p t * x p‖^2 ∂line R) =
      (∑ p ∈ fiber T i, ‖x p‖^2) * R := by
  let a : Stability.Lattice 1 → ℂ := fun k => x (Fin.cons (k 0) i)
  have he (p) (hp : p ∈ fiber T i) : Fin.cons (headMode p 0) i = p := by
    rw [← (Finset.mem_filter.mp hp).2]
    ext j
    cases j using Fin.cases <;> simp [tailMode,headMode]
  have hinj : Set.InjOn headMode (fiber T i : Set (Stability.Lattice (d+1))) := by
    intro p hp q hq h
    exact (he p hp).symm.trans (by rw [h,he q hq])
  have ht := GramFactor.integral_energy ((fiber T i).image headMode) hr a
  rw [Finset.sum_image hinj] at ht
  rw [one_integral hr (by unfold pulse; fun_prop)]
  refine Eq.trans ?_ (ht.trans ?_)
  · refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    rw [Finset.sum_image hinj]
    congr 2
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [pulse_character,smul_eq_mul,mul_comm]
    simp only [a,he p hp]
  · rw [pow_one]
    congr 1
    exact Finset.sum_congr rfl fun p hp => by simp only [a,he p hp]

theorem v_energy (hr : 0 < R) (T : Modeset d)
    (x : Coeff d) (i : Stability.Lattice d) :
    (∫ t, ‖∑ p ∈ fiber T i, velocity R p t * x p‖^2 ∂line R) =
      (∑ p ∈ fiber T i, (wave R p 0)^2 * ‖x p‖^2) * R := by
  simpa only [velocity,mul_assoc,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,
    Real.norm_eq_abs,mul_pow,sq_abs] using
    fiber_energy hr T (fun p => (Complex.I * (wave R p 0 : ℂ)) * x p) i

theorem t_int {a : ℝ → ℝ} (R : ℝ) (ha : Continuous a) : Integrable a (line R) :=
  ha.integrableOn_Icc.mono_set Ioo_subset_Icc_self

def kinetic (D : Disk d R τ) (T : Modeset d) (x : Coeff d) (t : ℝ) :=
  (∑ i, ‖lineMap D.S T (velocity R) x t i‖^2) -
    quad (diagR D.b * diagR D.b) (lineMap D.S T (pulse R) x t)

theorem kinetic_cont (D : Disk d R τ) (T : Modeset d) (x : Coeff d) :
    Continuous (kinetic D T x) := by
  unfold kinetic
  simp_rw [quad_diag,lineMap_apply]
  unfold velocity pulse
  fun_prop

theorem kinetic_energy (D : Disk d R τ) (hr : 0 < R) (ht : 0 < τ)
    (hT : ∀ p ∈ T, tailMode p ∈ D.S) (x : Coeff d) :
    (∫ t, kinetic D T x t ∂line R) = R * form T (dispersion R) x := by
  let a := fun (i : D.S) t => ‖∑ p ∈ fiber T i.val, velocity R p t * x p‖^2
  let b := fun (i : D.S) t => D.b i^2 * ‖∑ p ∈ fiber T i.val, pulse R p t * x p‖^2
  have ha (i) : Integrable (a i) (line R) := t_int R (by unfold a velocity pulse; fun_prop)
  have hb (i) : Integrable (b i) (line R) := t_int R (by unfold b pulse; fun_prop)
  have he (t) : kinetic D T x t = ∑ i, (a i t - b i t) := by
    rw [kinetic,quad_diag,Finset.sum_sub_distrib]
    simp only [a,b,fiber,lineMap_apply]
  simp_rw [he]
  have hi (i) (_ : i ∈ Finset.univ) : Integrable (fun t => a i t - b i t) (line R) :=
    (ha i).sub (hb i)
  rw [integral_finsetSum _ hi,form,
    ← fiber_sum hT,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_sub (ha i) (hb i)]
  unfold a b
  rw [v_energy hr,integral_const_mul,fiber_energy hr,D.b_sq ht,Finset.sum_mul,Finset.sum_mul,
    Finset.mul_sum,← Finset.sum_sub_distrib,Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [dispersion,wave_sq,(Finset.mem_filter.mp hp).2]
  ring

theorem pack_character (R : ℝ) (p : Stability.Lattice (d+1)) (t : ℝ) (y : X d) :
    character R p (pack t y) = pulse R p t * character R (tailMode p) y := by
  have he : inner ℝ (wave R p) (pack t y) = wave R p 0 * t +
      inner ℝ (wave R (tailMode p)) y := by
    rw [PiLp.inner_apply,Fin.sum_univ_succ,PiLp.inner_apply,pack_first]
    simp [wave,tailMode,mul_comm]
  unfold character pulse
  rw [he,Complex.ofReal_add,Complex.ofReal_mul,mul_add,Complex.exp_add,mul_assoc]

theorem poly_synth (R : ℝ) (x : Coeff d) (hT : ∀ p ∈ T, tailMode p ∈ S)
    (p : X (d+1) → ℝ) (q : S → ℝ)
    (hp : ∀ j ∈ T, ∀ i : S, tailMode j = i.val → p (wave R j) = q i)
    (t : ℝ) (y : X d) :
    poly R p (embed T x) (pack t y) =
      synth R q (lineMap S T (pulse R) x t) y := by
  rw [poly_embed,← fiber_sum hT,synth]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lineMap_apply,Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj => ?_
  obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hj
  rw [hp j h1 i h2,smul_eq_mul,pack_character,h2]
  ring

end Packing.PhaseCosts
