-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Represent the partial torsion functional using the closure of the y-gradients.
module
public import Packing.Core
public import Packing.Product.Modes

@[expose] public noncomputable section
open MeasureTheory Set Filter
open scoped RealInnerProductSpace ContDiff
namespace Packing.Product

variable {n r : ℕ} {F : Set (X (n+r))}

theorem projected_norm {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [AddCommGroup V] [Module ℝ V] (G : V →ₗ[ℝ] H) (z : H) :
    ∃ h : H, (∀ u, ⟪G u, h⟫ = ⟪G u, z⟫) ∧
      ‖h‖^2 = sSup (Set.range fun u => ⟪G u, z⟫ ^ 2 / ‖G u‖ ^ 2) := by
  let K := G.range.topologicalClosure
  let h := K.starProjection z
  have hrep (u) : ⟪G u, h⟫ = ⟪G u, z⟫ := by
    have hx : G u ∈ K := G.range.le_topologicalClosure (LinearMap.mem_range_self _ u)
    have ho : ⟪G u, z - h⟫ = 0 := K.sub_starProjection_mem_orthogonal z (G u) hx
    rwa [inner_sub_right, sub_eq_zero, eq_comm] at ho
  let A := Set.range fun u => ⟪G u, z⟫ ^ 2 / ‖G u‖ ^ 2
  have hub : ∀ a ∈ A, a ≤ ‖h‖^2 := by
    rintro _ ⟨u, rfl⟩
    change ⟪G u, z⟫ ^ 2 / ‖G u‖ ^ 2 ≤ _
    rw [← hrep]
    by_cases hu : G u = 0
    · simp [hu]
    rw [div_le_iff₀ (by positivity), mul_comm]
    have he := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (G u) h) 2
    rwa [sq_abs, mul_pow] at he
  refine ⟨h,hrep,le_antisymm ?_ (csSup_le (Set.range_nonempty _) hub)⟩
  have hb : BddAbove A := ⟨_,hub⟩
  have hm : h ∈ closure (Set.range G) := K.starProjection_apply_mem z
  have hf : IsClosed {x : H | ⟪x,h⟫ ^ 2 ≤ sSup A * ‖x‖ ^ 2} :=
    isClosed_le (by fun_prop : Continuous fun x : H => ⟪x,h⟫ ^ 2)
      (by fun_prop : Continuous fun x : H => sSup A * ‖x‖ ^ 2)
  have hi : Set.range G ⊆ {x : H | ⟪x,h⟫ ^ 2 ≤ sSup A * ‖x‖ ^ 2} := by
    rintro _ ⟨u, rfl⟩
    change ⟪G u,h⟫ ^ 2 ≤ _
    by_cases hu : G u = 0
    · simp [hu]
    rw [hrep, ← div_le_iff₀ (by positivity)]
    exact le_csSup hb ⟨u,rfl⟩
  have hh : ⟪h,h⟫ ^ 2 ≤ sSup A * ‖h‖ ^ 2 := closure_minimal hi hf hm
  rw [real_inner_self_eq_norm_sq] at hh
  by_cases hz : h = 0
  · rw [hz, norm_zero, zero_pow (by decide : 2 ≠ 0)]
    exact Real.sSup_nonneg (by rintro _ ⟨u,rfl⟩; positivity)
  change ‖h‖ ^ 2 ≤ sSup A
  exact le_of_mul_le_mul_right (by simpa only [sq] using hh) (by positivity : 0 < ‖h‖ ^ 2)




abbrev VField (n r : ℕ) (F : Set (X (n+r))) := Lp (X r) 2 (volume.restrict F)

def gradY (n r : ℕ) (u : X (n+r) → ℝ) (x : X (n+r)) : X r :=
  WithLp.toLp 2 (fun j => fderiv ℝ u x (EuclideanSpace.single (Fin.natAdd n j) 1))

theorem gradY_zero (u : HeatDomain.testFunctions F) {x : X (n+r)} (hx : x ∉ F) :
    gradY n r u x = 0 := by
  have hx' : x ∉ tsupport u.val := fun h => hx (u.property.2.2 h)
  ext j
  simp [gradY, fderiv_of_notMem_tsupport ℝ hx']

theorem gradY_cont (u : HeatDomain.testFunctions F) : Continuous (gradY n r u) := by
  have h := u.property.1.continuous_fderiv (by simp)
  unfold gradY
  fun_prop

theorem gradY_mem (u : HeatDomain.testFunctions F) :
    MemLp (gradY n r u) 2 (volume.restrict F) := by
  have h : HasCompactSupport (gradY n r u) := by
    refine u.property.2.1.mono' ?_
    intro x hx
    by_contra h'
    have hz := fderiv_of_notMem_tsupport ℝ h'
    exact hx (by ext; simp [gradY, hz])
  exact (gradY_cont u).memLp_of_hasCompactSupport h

def gradientMap (n r : ℕ) (F : Set (X (n+r))) :
    HeatDomain.testFunctions F →ₗ[ℝ] VField n r F where
  toFun u := (gradY_mem u).toLp _
  map_add' u v := by
    have eq : gradY n r (u+v).val = gradY n r u + gradY n r v := by
      ext x j
      change fderiv ℝ (u.val + v.val) x _ = _
      rw [fderiv_add (u.property.1.differentiable (by simp) x)
        (v.property.1.differentiable (by simp) x)]
      rfl
    exact (MemLp.toLp_congr _ _ (ae_of_all _ fun x => congrFun eq x)).trans
      ((gradY_mem u).toLp_add (gradY_mem v))
  map_smul' c u := by
    have eq : gradY n r (c • u).val = c • gradY n r u := by
      ext x j
      change fderiv ℝ (c • u.val) x _ = _
      rw [fderiv_const_smul (u.property.1.differentiable (by simp) x)]
      rfl
    exact (MemLp.toLp_congr _ _ (ae_of_all _ fun x => congrFun eq x)).trans
      (MemLp.toLp_const_smul c (gradY_mem u))

theorem grad_ae (u : HeatDomain.testFunctions F) :
    gradientMap n r F u =ᵐ[volume.restrict F] gradY n r u :=
  (gradY_mem u).coeFn_toLp

theorem grad_norm (u : HeatDomain.testFunctions F) :
    ‖gradientMap n r F u‖ ^ 2 = energyY n r u := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  have h : (∫ x in F, ‖gradY n r u x‖ ^ 2) = (∫ x, ‖gradY n r u x‖ ^ 2) := by
    exact setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => by simp [gradY_zero u hx])
  refine Eq.trans ?_ (h.trans ?_)
  · apply integral_congr_ae
    filter_upwards [grad_ae u] with x hx
    rw [hx, real_inner_self_eq_norm_sq]
  · simp only [energyY, EuclideanSpace.norm_sq_eq, gradY, Real.norm_eq_abs, sq_abs]


/-- Weak divergence in the last r variables. -/
def DivOne (n r : ℕ) (F : Set (X (n+r))) (h : VField n r F) : Prop :=
  ∀ u : HeatDomain.testFunctions F, ⟪gradientMap n r F u, h⟫ = -(∫ x, u.val x)

theorem integration_coordinate (u : HeatDomain.testFunctions F) (j : Fin r) :
    (∫ x in F, x (Fin.natAdd n j) * gradY n r u x j) = -(∫ x, u.val x) := by
  let i := Fin.natAdd n j
  let v : X (n+r) := EuclideanSpace.single i 1
  let f : X (n+r) →L[ℝ] ℝ := PiLp.proj 2 (fun _ => ℝ) i
  have hv (x) : fderiv ℝ f x v = 1 := by
    rw [f.fderiv]
    simp [f,v]
  have hu := u.property.1.continuous
  have hs := u.property.2.1
  have hd := u.property.1.continuous_fderiv (by simp)
  have hd' : Continuous (fun x => fderiv ℝ u.val x v) := by fun_prop
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun x hx => by rw [gradY_zero u hx]; simp)]
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := volume) (f := f) (g := u.val) (v := v)
    (by simpa only [hv,one_mul] using hu.integrable_of_hasCompactSupport hs)
    ((f.continuous.mul hd').integrable_of_hasCompactSupport ((hs.fderiv_apply ℝ v).mul_left))
    ((f.continuous.mul hu).integrable_of_hasCompactSupport hs.mul_left)
    (fun x _ => f.differentiableAt)
    (fun x _ => u.property.1.differentiable (by simp) x)
  simp only [hv, one_mul] at h
  exact h

theorem coordinate_field (ho : IsOpen F) (hv : volume F ≠ ⊤)
    {R : ℝ} (j : Fin r) (hR : ∀ x ∈ F, x (Fin.natAdd n j) ∈ Ioo 0 R) :
    ∃ h : VField n r F, DivOne n r F h := by
  let f : X (n+r) → X r := fun x => EuclideanSpace.single j (x (Fin.natAdd n j))
  have : IsFiniteMeasure (volume.restrict F) := ⟨by rw [Measure.restrict_apply_univ]; exact hv.lt_top⟩
  have hm : MemLp f 2 (volume.restrict F) := by
    apply MemLp.of_bound (C := R)
    · have he : f = fun x => x (Fin.natAdd n j) • (EuclideanSpace.single j 1 : X r) := by
        ext x i
        simp [f, PiLp.single_apply]
      rw [he]
      exact (show Continuous (fun x : X (n+r) =>
        x (Fin.natAdd n j) • (EuclideanSpace.single j 1 : X r)) by fun_prop).aestronglyMeasurable
    filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
    simpa [f, abs_of_pos (hR x hx).1] using (hR x hx).2.le
  refine ⟨hm.toLp _, fun u => ?_⟩
  rw [L2.inner_def, ← integration_coordinate u j]
  apply integral_congr_ae
  filter_upwards [grad_ae u, hm.coeFn_toLp] with x hx hx'
  rw [hx,hx']
  simp [f, EuclideanSpace.inner_single_right]

theorem torsion_field (ho : IsOpen F) (hv : volume F ≠ ⊤) {R : ℝ} (j : Fin r)
    (hR : ∀ x ∈ F, x (Fin.natAdd n j) ∈ Ioo 0 R) :
    ∃ h : VField n r F, DivOne n r F h ∧ ‖h‖ ^ 2 = torsionY n r F := by
  obtain ⟨z,hz⟩ := coordinate_field ho hv j hR
  obtain ⟨h,hg,hn⟩ := projected_norm (gradientMap n r F) z
  refine ⟨h, fun u => (hg u).trans (hz u), hn.trans ?_⟩
  unfold DivOne at hz
  unfold torsionY
  simp_rw [hz, neg_sq, grad_norm]
  congr 1
  ext y
  exact ⟨fun ⟨u,hu⟩ => ⟨u.val,u.property,hu⟩, fun ⟨u,hu,he⟩ => ⟨⟨u,hu⟩,he⟩⟩

end Packing.Product
