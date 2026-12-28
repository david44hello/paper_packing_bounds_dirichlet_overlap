-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.20 - Bound the horizontal spectral energy using the Dirichlet form on each horizontal slice.
module
public import Packing.Core
public import Packing.TensorModes.Gradient
public import Packing.TensorModes.Transform

@[expose] public noncomputable section
open MeasureTheory Set Filter
open scoped InnerProductSpace ComplexConjugate Topology ContDiff ENNReal
namespace Packing.TensorModes
open Packing.Product
variable {n r : ℕ}

attribute [local instance] torVol torProb

variable (P : Drum n r)

open HeatDomain

abbrev Tests := testFunctions P.F

def value (u v : Tests P) : H P :=
  Shell.valueMap P.F (rect P) u + Complex.I • Shell.valueMap P.F (rect P) v

def gradient (u v : Tests P) : G P :=
  Shell.gradMap P.F (rect P) u + Complex.I • Shell.gradMap P.F (rect P) v

theorem value_ae (u v : Tests P) :
    ∀ᵐ z ∂volume.restrict (rect P), value P u v z = (u.val z : ℂ) + Complex.I * v.val z := by
  let A := Shell.valueMap P.F (rect P)
  filter_upwards [Lp.coeFn_add (A u) (Complex.I • A v),Lp.coeFn_smul Complex.I (A v),
    Shell.value_ae (rect P) u,Shell.value_ae (rect P) v] with z hz hw hu hv
  exact hz.trans (by simp only [Pi.add_apply,hw,Pi.smul_apply,smul_eq_mul,A,hu,hv])

theorem gradient_ae (u v : Tests P) (j : Fin (n+r)) :
    ∀ᵐ z ∂volume.restrict (rect P), component P j (gradient P u v) z =
      (fderiv ℝ u.val z (EuclideanSpace.single j 1) : ℂ) +
      Complex.I * (fderiv ℝ v.val z (EuclideanSpace.single j 1) : ℂ) := by
  let A := Shell.gradMap P.F (rect P)
  filter_upwards [component_ae P j (gradient P u v),
    Lp.coeFn_add (A u) (Complex.I • A v),Lp.coeFn_smul Complex.I (A v),
    Shell.grad_ae (rect P) u,Shell.grad_ae (rect P) v] with z hj hz hw hu hv
  rw [hj]
  change (A u + Complex.I • A v : G P) z j = _
  rw [hz,Pi.add_apply,hw,Pi.smul_apply]
  unfold A
  rw [hu,hv]
  rfl

theorem slice_energy (u v : Tests P) :
    ∀ᵐ t : Torus r,
      energy (slice P u (unitCoord t)).val + energy (slice P v (unitCoord t)).val =
      P.k⁻¹ ^ 2 * ∑ i : Fin n, sliceMass P
        (component P (Fin.castAdd r i) (gradient P u v)) t := by
  have ha (w : Tests P) (t : Torus r) :
      energy (slice P w (unitCoord t)).val =
        ∫ x in P.base, ‖Shell.realGrad (slice P w (unitCoord t)) x‖^2 := by
    rw [← Shell.grad_energy (S := P.base) Subset.rfl,← norm_l2]
    apply integral_congr_ae
    filter_upwards [Shell.grad_ae P.base (slice P w (unitCoord t))] with x hx
    rw [hx]
  let g (i : Fin n) := component P (Fin.castAdd r i) (gradient P u v)
  have h1 (i) := (sample_mem P (Lp.memLp (g i))).norm.integrable_sq.prod_left_ae
  have h2 (i : Fin n) := Measure.ae_ae_of_ae_prod
    (Measure.measurePreserving_swap.quasiMeasurePreserving.ae
      (sample_ae P (gradient_ae P u v (Fin.castAdd r i))))
  filter_upwards [ae_all_iff.mpr h1,ae_all_iff.mpr h2] with t ht hz
  rw [ha,ha,← integral_add (Shell.grad_mem P.base _).norm.integrable_sq
    (Shell.grad_mem P.base _).norm.integrable_sq]
  unfold sliceMass
  rw [← integral_finsetSum _ (fun i _ => ht i),← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_all_iff.mpr hz] with x hx
  rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2,← Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  specialize hx i
  dsimp only [Prod.swap, sample] at hx
  simp only [g, sample, hx,Shell.realGrad,WithLp.ofLp_toLp,slice_deriv,
    Complex.sq_norm,Complex.normSq_apply,Complex.ofReal_re,Complex.ofReal_im,Complex.add_re,
    Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im]
  ring


def realCoeff (i : ℕ) (u : testFunctions P.base) :=
  ∫ x in P.base, (modes P).φ i x * u.val x

theorem realCoeff_int (i : ℕ) (u : testFunctions P.base) :
    IntegrableOn (fun x => (modes P).φ i x * u.val x) P.base := by
  have hh : MemLp ((modes P).φ i) 2 (volume.restrict P.base) :=
    (Lp.memLp (P.flow.basis i)).ae_eq ((commonModes P.regular P.flow).choose_spec i)
  exact hh.integrable_mul
    (show MemLp u.val 2 (volume.restrict P.base) from
      (u.property.1.continuous.memLp_of_hasCompactSupport u.property.2.1).restrict P.base)

theorem projection_real (u v : Tests P) :
    ∀ᵐ t : Torus r, ∀ i, ‖projection P (value P u v) i t‖^2 =
      realCoeff P i (slice P u (unitCoord t))^2 + realCoeff P i (slice P v (unitCoord t))^2 := by
  have ha := Measure.ae_ae_of_ae_prod
    (Measure.measurePreserving_swap.quasiMeasurePreserving.ae (sample_ae P (value_ae P u v)))
  filter_upwards [ha] with t ht
  intro i
  let f := slice P u (unitCoord t)
  let g := slice P v (unitCoord t)
  have he : projection P (value P u v) i t =
      (realCoeff P i f : ℂ) + Complex.I * realCoeff P i g := by
    unfold projection realCoeff
    erw [← integral_complex_ofReal,← integral_complex_ofReal,← integral_const_mul,
      ← integral_add ((realCoeff_int P i f).ofReal (𝕜 := ℂ))
        (((realCoeff_int P i g).ofReal (𝕜 := ℂ)).const_mul Complex.I)]
    apply integral_congr_ae
    filter_upwards [ht,modes_ae P i] with x hx hy
    change value P u v (sample P (x,t)) = _ at hx
    rw [hx,hy,Complex.conj_ofReal]
    change ((modes P).φ i x : ℂ) * ((f.val x : ℂ) + Complex.I * g.val x) = _
    push_cast
    ring!
  rw [he,Complex.sq_norm,Complex.normSq_apply]
  simp [sq,f,g]

theorem horizontal_test (u v : Tests P) (s : Finset ℕ) :
    (∑ i ∈ s, P.eig i * (∫ t, ‖projection P (value P u v) i t‖^2)) ≤
      P.k⁻¹ ^ 2 * ∑ i : Fin n, ∫ t, sliceMass P
        (component P (Fin.castAdd r i) (gradient P u v)) t := by
  let f := value P u v
  let g (i : Fin n) := component P (Fin.castAdd r i) (gradient P u v)
  have hi (i : ℕ) : Integrable (fun t => P.eig i * ‖projection P f i t‖^2) :=
    (projection_l2 P f i).norm.integrable_sq.const_mul _
  have hj (i) := mass_integrable P (g i)
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum _ (fun i _ => hi i),← integral_finsetSum _ (fun i _ => hj i),
    ← integral_const_mul]
  apply integral_mono_ae (integrable_finsetSum _ fun i _ => hi i)
    ((integrable_finsetSum _ fun i _ => hj i).const_mul _)
  filter_upwards [slice_energy P u v,projection_real P u v] with t ht hv
  rw [← ht]
  simp only [f,hv,mul_add,Finset.sum_add_distrib]
  exact add_le_add (baseBessel P.regular (modes P) s _)
    (baseBessel P.regular (modes P) s _)


theorem eig_nn (i : ℕ) : 0 ≤ P.eig i := (bounded_identification P.regular).2.2.1 i

theorem horiz_sample (θ : Torus r) (f : H P) (s : Finset (Mode r)) :
    (∑ a ∈ s, P.eig a.1 * ‖⟪basis P θ a,f⟫_ℂ‖^2) ≤
      P.jac⁻¹ * ∑ i ∈ s.image Prod.fst, P.eig i * (∫ t, ‖projection P f i t‖^2) := by
  classical
  have hs : s ⊆ (s.image Prod.fst) ×ˢ (s.image Prod.snd) := fun a ha =>
    Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ ha,Finset.mem_image_of_mem _ ha⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg hs (fun a _ _ =>
    mul_nonneg (eig_nn P _) (sq_nonneg _))).trans ?_
  rw [Finset.sum_product,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  simp only [coeff_eq, ← Finset.mul_sum]
  rw [mul_left_comm P.jac⁻¹]
  apply mul_le_mul_of_nonneg_left _ (eig_nn P i)
  refine (sum_le_hasSum (s.image Prod.snd) (fun _ _ => sq_nonneg _)
    (UnitAddTorus.hasSum_sq_mFourierCoeff (wave P θ f i))).trans_eq ?_
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [wave_ae P θ f i] with t ht
  rw [ht,profile_norm]

set_option maxHeartbeats 600000 in
theorem horizontal (θ : Torus r) {f : H P} {g : G P}
    (h : (f,g) ∈ Shell.graph P.F (rect P)) (s : Finset (Mode r)) :
    P.k^2 * (∑ a ∈ s, P.eig a.1 * ‖⟪basis P θ a,f⟫_ℂ‖^2) ≤
      ∑ i : Fin n, ‖component P (Fin.castAdd r i) g‖^2 := by
  let C := fun z : Shell.Pair (rect P) =>
    P.k^2 * (∑ a ∈ s, P.eig a.1 * ‖⟪basis P θ a,z.1⟫_ℂ‖^2) ≤
      ∑ i : Fin n, ‖component P (Fin.castAdd r i) z.2‖^2
  have hc : IsClosed {z | C z} := by
    unfold C
    apply isClosed_le <;> fun_prop
  change C (f,g)
  refine closure_minimal (s := (Submodule.span ℂ (range (Shell.pairOf P.F (rect P))) :
    Set (Shell.Pair (rect P)))) ?_ hc h
  intro z hz
  obtain ⟨u,v,rfl⟩ := Shell.span_pair_decompose _ hz
  change C (value P u v,gradient P u v)
  unfold C
  dsimp only
  refine (mul_le_mul_of_nonneg_left
    ((horiz_sample P θ (value P u v) s).trans
      (mul_le_mul_of_nonneg_left (horizontal_test P u v _) (inv_nonneg.mpr (jac_pos P).le)))
        (sq_nonneg _)).trans_eq ?_
  simp only [mass_eq,← Finset.mul_sum]
  have hk := P.hk
  have hj := jac_pos P
  field_simp

end Packing.TensorModes
