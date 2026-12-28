-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.30 - Spectral estimates for the product bound with a separate direct chord-field argument.
module
public import Packing.Core
public import Packing.Choice
public import Packing.Product.BaseHeat
public import Packing.Product.Slices
public import Packing.Product.Matrix

@[expose] public noncomputable section
open MeasureTheory Set Filter
namespace Packing.Product
variable {n r m : ℕ}

local instance finishMeasure : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance finishProb : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)


/-- The two normalized moments in (5.1) and (5.2). -/
def Drum.torsionM (P : Drum n r) := P.k^2 * torsionY n r P.F / P.V

def Drum.chordM (P : Drum n r) (U : Fin m → Set (X (n+r))) (v : Fin m → X (n+r)) :=
  P.k * chords U v / P.V

theorem Drum.Vpos {P : Drum n r} (M : Modes P) : 0 < P.V := by
  have hk := P.hk
  have hz := M.Zpos
  unfold Drum.Z at hz
  exact pos_of_mul_pos_right hz (mul_nonneg (weyl_pos _ le_rfl).le (by positivity))

theorem Drum.torsionM_nn (P : Drum n r) : 0 ≤ P.torsionM :=
  div_nonneg (mul_nonneg (sq_nonneg _) (torsionY_nonneg _)) ENNReal.toReal_nonneg

theorem Drum.chordM_nn (P : Drum n r) (U : Fin m → Set (X (n+r))) (v : Fin m → X (n+r)) :
    0 ≤ P.chordM U v :=
  div_nonneg (mul_nonneg P.hk.le (Finset.sum_nonneg fun _ _ =>
    integral_nonneg fun _ => ENNReal.toReal_nonneg)) ENNReal.toReal_nonneg

theorem normalized {P : Drum n r} (M : Modes P) (b : ℝ) :
    P.k ^ (n+r) * b = P.Z * (b / P.V) / L (n+r) := by
  have hv := Drum.Vpos M
  have hl : 0 < L (n+r) := weyl_pos _ le_rfl
  unfold Drum.Z
  field_simp

theorem Drum.torsion_field (P : Drum n r) :
    ∃ h : VField n r P.F, DivOne n r P.F h ∧ ‖h‖ ^ 2 = torsionY n r P.F := by
  have hv : volume P.F ≠ ⊤ := by
    have hB : 0 < vol P.B := ENNReal.toReal_pos
      (P.ho.measure_pos volume P.hne).ne' P.hb.measure_lt_top.ne
    have h : 0 < P.V := P.volume_box.symm ▸ mul_pos hB (pow_pos P.hR r)
    have hs : volume (productBox P.B r P.R) ≠ ⊤ := by
      intro he
      simp [Drum.V, vol, he] at h
    exact ne_top_of_le_ne_top hs (measure_mono P.sub)
  have hr := P.hr
  let j : Fin r := ⟨0, by omega⟩
  exact Packing.Product.torsion_field P.hF hv j (fun _ hx => (P.sub hx).2 j)

theorem Drum.torsion_control (P : Drum n r) (u : HeatDomain.testFunctions P.F) :
    (∫ x, u.val x)^2 ≤ torsionY n r P.F * energyY n r u := by
  obtain ⟨h,hdiv,hT⟩ := P.torsion_field
  have he := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm
    (gradientMap n r P.F u) h) 2
  rw [sq_abs, hdiv u, neg_sq, mul_pow, hT, grad_norm, mul_comm] at he
  exact he

theorem energyY_le {F : Set (X (n+r))} (u : HeatDomain.testFunctions F) :
    energyY n r u.val ≤ HeatDomain.energy u.val := by
  have hs := u.property.2.1
  have hd := u.property.1.continuous_fderiv (by simp)
  have hi (i : Fin (n+r)) : Integrable (fun x =>
      (fderiv ℝ u.val x (EuclideanSpace.single i 1))^2) := by
    have hc : Continuous (fun x => fderiv ℝ u.val x (EuclideanSpace.single i 1)) :=
      by fun_prop
    exact (hc.memLp_of_hasCompactSupport (μ := volume) (p := 2)
      (hs.fderiv_apply ℝ (EuclideanSpace.single i 1))).integrable_sq
  refine integral_mono_of_nonneg
    (ae_of_all _ (fun _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
    (integrable_finsetSum _ fun i _ => hi i) (ae_of_all _ (fun x => ?_))
  dsimp only
  rw [Fin.sum_univ_add]
  exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem Drum.torsion_le (P : Drum n r) : Packing.torsion P.F ≤ torsionY n r P.F := by
  apply csSup_le
  · exact Set.Nonempty.image _ ⟨0, (HeatDomain.testFunctions P.F).zero_mem⟩
  rintro _ ⟨u,hu,rfl⟩
  change (∫ x, u x)^2 / HeatDomain.energy u ≤ _
  have hT := torsionY_nonneg (n := n) (r := r) P.F
  have hE : 0 ≤ HeatDomain.energy u :=
    integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  rcases hE.eq_or_lt with he|he
  · simpa only [← he, div_zero] using hT
  exact (div_le_iff₀ he).mpr ((P.torsion_control ⟨u,hu⟩).trans
    (mul_le_mul_of_nonneg_left (energyY_le (n := n) (r := r) ⟨u,hu⟩) hT))

/-- The spectral resolution in Packing.TensorModes gives the expansion of the counted
space in each phase and convergence in the product form after testing
against the conjugate of each output wave. The base is the fixed real
Dirichlet basis from HeatDomain, complexified in Drum.phi. -/
def ProductResolution : Prop :=
  ∀ (n r : ℕ) (P : Drum n r), ∃ T : ∀ θ, Expansion P.q (P.energy θ),
    ∀ θ a, Nonempty (FormConvergence P P.phi θ a (T θ))

structure AtScale {P : Drum n r} (M : Modes P) {e : ℝ} (C : ℝ) {t : ℝ}
    (U : Removal M e t) where
  basis : BaseSystem P C
  form : ProductForm U basis.phi

def constant (d : ℕ) (C : ℝ) := 12 * C ^ 3 / L d

namespace AtScale
variable {P : Drum n r} {M : Modes P} {e C t : ℝ} {R : Removal M e t} (D : AtScale M C R)
include D

theorem torsion (ht : admissible e t) (hc : 1 ≤ C) (ha : Angular r e C) :
    (P.q : ℝ) ≤ (∫ θ, R.charge θ) +
      P.Z * t * (constant (n+r) C * psi r t * P.torsionM) := by
  have hC := zero_lt_one.trans_le hc
  have hp := psi_pos r ht.1 (by linarith [ht.2.1])
  obtain ⟨h₀,heq,hn⟩ := P.torsion_field
  let Y := D.basis.lift h₀
  have hrep := D.basis.represents h₀
  have pair := product_pairing (F := Y) heq hrep D.form
  obtain ⟨hint,hT⟩ := P.mass_scale hrep
  rw [hn, normalized M] at hT
  have h := R.mean_count ht.1 (R.unfoldPhase ht.1) pair
    (R.finite_mean Y (R.unfoldPhase ht.1) ht hC ha (fun S =>
      mul_le_mul_of_nonneg_left (profile_field r ht.1 (fun l => ‖P.freq l‖) Y.mass
        (fun _ => norm_nonneg _) Y.mass_nn Y.mass_zero S
        (Y.torsion_fourier hint hT S)) hp.le))
  refine h.trans (add_le_add_right ?_ _)
  have hL : 0 < L (n+r) := weyl_pos _ le_rfl
  have h0 := M.Zpos
  have hm := P.torsionM_nn
  have h1 := ht.1
  change 6 * (C^2 * t * (psi r t * (P.Z * P.torsionM / L (n+r)))) ≤ _
  unfold constant
  calc
    _ = (6 : ℝ) * (C^2 * t * psi r t * P.Z * P.torsionM / L (n+r)) := by ring
    _ ≤ 12 * C * (C^2 * t * psi r t * P.Z * P.torsionM / L (n+r)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by ring

end AtScale

theorem window_exists (n r : ℕ) : ∃ e, Window n r e := by
  let p := 1 + n / (2 : ℝ)
  let K := 13 * L 2 * smallCost (Weyl 1 n) p
  have hp : 0 < p := by unfold p; positivity
  have hL : 0 < L (n+r) := weyl_pos _ le_rfl
  have hK : 0 < K := by
    have h1 : 0 < L 2 := weyl_pos _ le_rfl
    have h2 := weyl_pos n (show 0 ≤ (1 : ℝ) by norm_num)
    unfold K smallCost
    positivity
  let e := min (1/4) (min (1 / (2*p)) ((L (n+r) / 4) / K))
  have he : 0 < e := by unfold e; positivity
  have h1 : e ≤ 1/4 := min_le_left _ _
  have h2 : e ≤ min (1/(2*p)) ((L (n+r) / 4) / K) := min_le_right _ _
  refine ⟨e, he, by linarith, ?_, ?_⟩
  · change 2 * e * p ≤ 1
    linarith only [(le_div_iff₀ (by positivity : 0 < 2*p)).mp (h2.trans (min_le_left _ _))]
  · exact (mul_comm K e).trans_le ((le_div_iff₀ hK).mp (h2.trans (min_le_right _ _)))


theorem gains (r : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    (0 < gain r u ∧ gain r u ≤ 1) ∧ (0 < chordGain r u ∧ chordGain r u ≤ 1) := by
  have h1 : 1 ≤ Real.log (Real.exp 1 + u) := by
    simpa using Real.log_le_log (Real.exp_pos 1) (le_add_of_nonneg_right hu)
  have h2 : 1 ≤ 1 + u := by linarith
  have h3 : 1 ≤ (1+u)^2 := one_le_pow₀ h2
  have h4 : 1 ≤ (1+u)*Real.log (Real.exp 1 + u) := one_le_mul_of_one_le_of_one_le h2 h1
  have h5 : 1 ≤ (1+u)*Real.log (Real.exp 1 + u)^2 :=
    one_le_mul_of_one_le_of_one_le h2 (one_le_pow₀ h1)
  have inv (a : ℝ) (ha : 1 ≤ a) : 0 < a⁻¹ ∧ a⁻¹ ≤ 1 :=
    ⟨inv_pos.mpr (zero_lt_one.trans_le ha), inv_le_one_of_one_le₀ ha⟩
  unfold gain chordGain
  split
  · exact ⟨inv _ h3, inv _ h3⟩
  · exact ⟨inv _ h4, inv _ h5⟩


/-- The shared optimizer is also enough for the extra upper limit on t:
evaluate the torsion estimate at moment one to bound its common multiplier. -/
theorem choose_step (r : ℕ) {K κ : ℝ} (hK : 0 < K) (hk : 0 < κ) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1/32 ∧ δ ≤ κ ∧ ∀ u : ℝ, 0 ≤ u →
      K * psi r (δ * gain r u) * u ≤ 1/4 ∧
      K * chordRate r (δ * chordGain r u) * u ≤ 1/4 := by
  obtain ⟨hg,hg'⟩ := (gains r (zero_le_one : (0 : ℝ) ≤ 1)).1
  let ε := min (1/4) (K * (κ * gain r 1))
  obtain ⟨δ, hd, hd', h⟩ := Packing.small_parameter r K ε hK (by unfold ε; positivity)
  have h1 := (h 1 zero_le_one).1
  rw [mul_one] at h1
  have hl := psi_ge r (mul_pos hd hg)
    ((mul_le_of_le_one_right hd.le hg').trans (by linarith))
  have h2 := (mul_le_mul_of_nonneg_left hl hK.le).trans (h1.trans (min_le_right _ _))
  exact ⟨δ, hd, hd', le_of_mul_le_mul_right (le_of_mul_le_mul_left h2 hK) hg,
    fun u hu => ⟨(h u hu).1.trans (min_le_left _ _), (h u hu).2.trans (min_le_left _ _)⟩⟩

def Saved (P : Drum n r) (c : ℝ) :=
  (P.q : ℝ) / P.Z ≤ 1 - c * gain r P.torsionM ∧
  ∀ (m : ℕ) (U : Fin m → Set (X (n+r))) (v : Fin m → X (n+r)),
    pieces P.F U v → vertical n r v →
    (P.q : ℝ) / P.Z ≤ 1 - c * chordGain r (P.chordM U v)

theorem saved_mono {P : Drum n r} {c c' : ℝ} (h : Saved P c) (hle : c' ≤ c) :
    Saved P c' := by
  refine ⟨h.1.trans (sub_le_sub_left
    (mul_le_mul_of_nonneg_right hle (gains _ P.torsionM_nn).1.1.le) _), ?_⟩
  intro m U v hu hv
  exact (h.2 m U v hu hv).trans (sub_le_sub_left
    (mul_le_mul_of_nonneg_right hle (gains _ (P.chordM_nn U v)).2.1.le) _)

theorem step_ok {δ e g : ℝ} (hd : 0 < δ) (hs : δ < 1/32)
    (he : δ ≤ e/32) (hg : 0 < g ∧ g ≤ 1) : admissible e (δ*g) := by
  have h := mul_le_of_le_one_right hd.le hg.2
  exact ⟨mul_pos hd hg.1, h.trans_lt hs, by linarith⟩

theorem finish_small {P : Drum n r} {M : Modes P} {e δ C g b : ℝ}
    (hb : Berezin) (hw : Window n r e) (ht : admissible e (δ*g))
    (gap : r = 2 → P.gap ≤ e^2 * P.W) {U : Removal M e (δ*g)} (_D : AtScale M C U)
    (h : (P.q : ℝ) ≤ (∫ θ, U.charge θ) + P.Z * (δ*g) * b) (hb' : b ≤ 1/4) :
    (P.q : ℝ) / P.Z ≤ 1 - δ / 2 * g := by
  rw [div_le_iff₀ M.Zpos]
  linarith only [h, U.charge_avg hb hw ht gap,
    mul_le_mul_of_nonneg_left hb' (mul_pos M.Zpos ht.1).le]

theorem finish_large {P : Drum n r} (M : Modes P) {e δ g : ℝ} (hd : 0 < δ)
    (hl : δ ≤ L 2 * e^2 / L (n+r)) (hr : r = 2) (hgap : e^2 * P.W ≤ P.gap)
    (hg : g ≤ 1) : (P.q : ℝ) / P.Z ≤ 1 - δ / 2 * g := by
  have hL : 0 < L (n+r) := weyl_pos _ le_rfl
  have h := M.planar_large hr hgap
  rw [div_le_iff₀ M.Zpos]
  have hh := mul_le_mul_of_nonneg_right
    ((mul_le_of_le_one_right (by positivity : 0 ≤ δ/2) hg).trans
      (show δ/2 ≤ δ by linarith)) M.Zpos.le
  have hh' := mul_le_mul_of_nonneg_right ((le_div_iff₀ hL).mp hl)
    (mul_pos P.Qpos P.Wpos).le
  rw [M.normalization] at h hh ⊢
  linarith only [h, hh, hh']

end Packing.Product
