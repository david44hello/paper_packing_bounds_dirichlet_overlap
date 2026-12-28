-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Product spectral counting and the mean cost of the extra planar rows.
module
public import Packing.Core
public import Packing.Product.Periodization

@[expose] public noncomputable section
open MeasureTheory Set Filter
open scoped Pointwise
namespace Packing.Product
local instance latticeMeasure : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance latticeProb : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {n r : ℕ}

namespace Drum
variable (P : Drum n r)

theorem eig_finite (a : ℝ) : {i | P.eig i ≤ a}.Finite := by
  have h := HeatDomain.eigenvalue_atTop P.hn P.baseOpen P.baseNE P.baseBound.measure_lt_top.ne
  obtain ⟨N, hN⟩ := (h.eventually_gt_atTop a).exists_forall_of_atTop
  exact (Set.finite_Iio N).subset fun i hi => lt_of_not_ge fun hn => (hN i hn).not_ge hi

theorem lattice_finite (a : ℝ) (θ : Torus r) :
    {l | ‖P.momentum θ l‖ ^ 2 ≤ a}.Finite := by
  obtain ⟨N,hN⟩ := exists_nat_gt (Real.sqrt a / P.scale + 1)
  refine (Set.finite_Icc (fun _ : Fin r => -(N : ℤ)) (fun _ => (N : ℤ))).subset ?_
  intro l hl
  have hall (j : Fin r) : -(N : ℤ) ≤ l j ∧ l j ≤ (N : ℤ) := by
    have h1 : ‖P.momentum θ l j‖ ^ 2 ≤ ‖P.momentum θ l‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.single_le_sum (f := fun i => ‖P.momentum θ l i‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
    have h2 := Real.le_sqrt_of_sq_le (h1.trans hl)
    rw [Real.norm_eq_abs] at h2
    let u := (AddCircle.equivIoc 1 0 (θ j)).val
    have h3 : u ∈ Ioc 0 (0 + 1) := (AddCircle.equivIoc 1 0 (θ j)).property
    change |P.scale * (u + l j)| ≤ Real.sqrt a at h2
    rw [abs_mul, abs_of_pos P.scale_pos, mul_comm, ← le_div_iff₀ P.scale_pos] at h2
    obtain ⟨h4,h5⟩ := abs_le.mp h2
    have hh : -(N : ℝ) ≤ (l j : ℝ) ∧ (l j : ℝ) ≤ N :=
      ⟨by linarith [h3.2], by linarith [h3.1]⟩
    exact_mod_cast hh
  exact ⟨fun j => (hall j).1, fun j => (hall j).2⟩

theorem energy_finite (a : ℝ) (θ : Torus r) : {i | P.energy θ i ≤ a}.Finite := by
  refine ((P.eig_finite a).prod (P.lattice_finite a θ)).subset ?_
  intro i hi
  unfold energy at *
  change P.eig i.1 + ‖P.momentum θ i.2‖ ^ 2 ≤ a at hi
  exact ⟨(le_add_of_nonneg_right (sq_nonneg _)).trans hi,
    (le_add_of_nonneg_left (P.eig_nonneg _)).trans hi⟩

def low (a : ℝ) (θ : Torus r) := (P.energy_finite a θ).toFinset

@[simp] theorem low_mem (a : ℝ) (θ : Torus r) (i : Mode r) :
    i ∈ P.low a θ ↔ P.energy θ i ≤ a := (P.energy_finite a θ).mem_toFinset

end Drum

theorem pow_sqrt (r : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    Real.sqrt x ^ r = x ^ ((r : ℝ)/2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hx, one_div, mul_comm, div_eq_mul_inv]

theorem ball_constant (r : ℕ) : Real.sqrt Real.pi ^ r / Real.Gamma (r / (2:ℝ) + 1) =
    (2*Real.pi)^r * L r := by
  unfold L Weyl
  have hg := Real.Gamma_pos_of_pos (show 0 < (r : ℝ)/2 + 1 by positivity)
  rw [add_zero, Real.Gamma_one, add_comm (1 : ℝ) ((r : ℝ)/2),
    ← pow_sqrt _ (by positivity), Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4)]
  rw [show Real.sqrt 4 = 2 by norm_num, mul_pow, mul_pow]
  field_simp
  rw [← pow_mul, Nat.mul_comm, pow_mul, Real.sq_sqrt Real.pi_pos.le]

def sublevel (r : ℕ) (a : ℝ) : Set (X r) := {p | ‖p‖ ^ 2 ≤ a}
def strictSub (r : ℕ) (a : ℝ) : Set (X r) := {p | ‖p‖ ^ 2 < a}

theorem sublevel_vol (r : ℕ) (hr : 2 ≤ r) (a : ℝ) :
    vol (sublevel r a) = (2*Real.pi)^r * L r * max a 0 ^ ((r : ℝ)/2) := by
  have : NeZero r := ⟨by omega⟩
  have hp : 0 < (r : ℝ)/2 := by positivity
  rcases le_or_gt 0 a with ha|ha
  · have hs : sublevel r a = Metric.closedBall 0 (Real.sqrt a) := by
      ext x
      simp only [sublevel, mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right,
        Real.le_sqrt (norm_nonneg x) ha]
    have hg := Real.Gamma_pos_of_pos (show 0 < (r : ℝ)/2 + 1 by positivity)
    rw [hs, vol, EuclideanSpace.volume_closedBall, Fintype.card_fin, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal
      (by positivity), ball_constant, max_eq_left ha, pow_sqrt r ha, mul_comm]
  · have hs : sublevel r a = ∅ :=
      eq_empty_of_forall_notMem fun x hx => (sq_nonneg ‖x‖).not_gt (lt_of_le_of_lt hx ha)
    simp [hs, vol, max_eq_right ha.le, Real.zero_rpow hp.ne']


theorem strict_vol (r : ℕ) (hr : 2 ≤ r) (a : ℝ) :
    vol (strictSub r a) = (2*Real.pi)^r * L r * max a 0 ^ ((r : ℝ)/2) := by
  have : NeZero r := ⟨by omega⟩
  have hp : 0 < (r : ℝ)/2 := by positivity
  rcases lt_or_ge 0 a with ha|ha
  · have hs : strictSub r a = Metric.ball 0 (Real.sqrt a) := by
      ext x
      simp only [strictSub, mem_ofPred_eq, Metric.mem_ball, dist_zero_right,
        Real.lt_sqrt (norm_nonneg x)]
    have hg := Real.Gamma_pos_of_pos (show 0 < (r : ℝ)/2 + 1 by positivity)
    rw [hs, vol, EuclideanSpace.volume_ball, Fintype.card_fin, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal
      (by positivity), ball_constant, max_eq_left ha.le, pow_sqrt r ha.le, mul_comm]
  · have hs : strictSub r a = ∅ :=
      eq_empty_of_forall_notMem fun x hx => (sq_nonneg ‖x‖).not_gt (lt_of_lt_of_le hx ha)
    simp [hs, vol, max_eq_right ha, Real.zero_rpow hp.ne']

theorem indicatorTest (U : Set (X r)) (hm : MeasurableSet U)
    (a : ℝ) (ha : ∀ x ∈ U, ‖x‖ ^ 2 ≤ a) : Test (U.indicator fun _ => (1 : ℝ)) where
  meas := measurable_const.indicator hm
  bound := fun x => by by_cases h : x ∈ U <;> simp [h]
  supp := ⟨Real.sqrt a, fun x hx => indicator_of_notMem
    (fun hu => (Real.le_sqrt_of_sq_le (ha x hu)).not_gt hx) _⟩

def occupancy (S : Finset (Mode r)) (i : ℕ) : ℝ :=
  ((S.filter fun a => a.1 = i).card : ℝ)

theorem occupancy_sum (S : Finset (Mode r)) (i : ℕ) (U : Set (X r))
    (p : Lattice r → X r) (hm : ∀ l, (i,l) ∈ S ↔ p l ∈ U) :
    HasSum (fun l => U.indicator (fun _ => (1 : ℝ)) (p l)) (occupancy S i) := by
  classical
  let T := S.filter (fun a => a.1 = i)
  have inj : InjOn Prod.snd (T : Set (Mode r)) := by
    intro a ha b hb heq
    exact Prod.ext ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm) heq
  have h : ∀ l, l ∈ T.image Prod.snd ↔ p l ∈ U := by
    intro l
    rw [← hm]
    refine ⟨fun hh => ?_, fun hh =>
      Finset.mem_image.mpr ⟨(i,l),Finset.mem_filter.mpr ⟨hh,rfl⟩,rfl⟩⟩
    rcases Finset.mem_image.mp hh with ⟨⟨a,b⟩, h1, rfl⟩
    obtain ⟨ha, h2⟩ := Finset.mem_filter.mp h1
    simpa only [← h2] using ha
  have hs : HasSum (fun l => U.indicator (fun _ => (1 : ℝ)) (p l))
      (∑ l ∈ T.image Prod.snd, U.indicator (fun _ => (1 : ℝ)) (p l)) :=
    hasSum_sum_of_ne_finset_zero (fun l hl => indicator_of_notMem ((h l).not.mp hl) _)
  have hsum := Finset.sum_congr (s₁ := T.image Prod.snd) (f :=
    fun l => U.indicator (fun _ => (1 : ℝ)) (p l)) rfl
      (fun l hl => indicator_of_mem ((h l).mp hl) (fun _ => (1 : ℝ)))
  rw [hsum, Finset.sum_const, Finset.card_image_of_injOn inj, nsmul_eq_mul, mul_one] at hs
  exact hs


theorem occ_hasSum (S : Finset (Mode r)) : HasSum (occupancy S) (S.card : ℝ) := by
  let I := S.image Prod.fst
  have h (i) (hi : i ∉ I) : occupancy S i = 0 := by
    have h' : (S.filter fun a => a.1 = i) = ∅ := Finset.filter_eq_empty_iff.mpr
      fun a ha h => hi (Finset.mem_image.mpr ⟨a,ha,h⟩)
    simp [occupancy, h']
  have hsum : (∑ i ∈ I, occupancy S i) = S.card := by
    simpa only [occupancy, Finset.sum_const, nsmul_eq_mul, mul_one] using
      Finset.sum_fiberwise_of_maps_to (g := Prod.fst) (t := I) (s := S)
        (fun _ h => Finset.mem_image_of_mem _ h) (fun _ => (1 : ℝ))
  exact hsum ▸ hasSum_sum_of_ne_finset_zero h

namespace Drum
variable (P : Drum n r)

theorem low_base (a : ℝ) (i : ℕ) :
    Integrable (fun θ => occupancy (P.low a θ) i) ∧
    (∫ θ, occupancy (P.low a θ) i) =
      P.Q * L r * max (a - P.eig i) 0 ^ ((r : ℝ)/2) := by
  have hm : MeasurableSet (sublevel r (a - P.eig i)) :=
    measurableSet_le (by fun_prop : Measurable fun x : X r => ‖x‖^2) measurable_const
  have h := P.periodize (indicatorTest _ hm (a - P.eig i) (fun x hx => hx))
    (fun θ => occupancy (P.low a θ) i)
    (fun θ => occupancy_sum _ _ _ (P.momentum θ) (fun l => by
      rw [P.low_mem, energy]
      exact le_sub_iff_add_le'.symm))
  refine ⟨h.1, h.2.trans ?_⟩
  rw [integral_indicator hm, setIntegral_const, smul_eq_mul, mul_one]
  change P.Q / _ * vol (sublevel r _) = _
  rw [sublevel_vol r P.hr]
  field_simp

theorem average_low (a : ℝ) :
    Integrable (fun θ => ((P.low a θ).card : ℝ)) ∧
    (∫ θ, ((P.low a θ).card : ℝ)) =
      P.Q * L r * HeatDomain.rieszMean ((r : ℝ)/2) P.base a := by
  let g := fun i θ => occupancy (P.low a θ) i
  have hi (i) : Integrable (g i) := (P.low_base a i).1
  have hn (i θ) : 0 ≤ g i θ := Nat.cast_nonneg _
  have hs := (HeatDomain.hasSum_riesz P.hn P.baseOpen P.baseNE P.baseBound.measure_lt_top.ne
    (show 0 < (r : ℝ)/2 by have := P.hr; positivity) a).mul_left (P.Q * L r)
  have hsum : HasSum (fun i => ∫ θ, g i θ)
      (P.Q * L r * HeatDomain.rieszMean ((r : ℝ)/2) P.base a) :=
    hs.congr_fun (fun i => (P.low_base a i).2)
  have he : (fun θ => ((P.low a θ).card : ℝ)) = fun θ => ∑' i, g i θ :=
    funext fun θ => (occ_hasSum (P.low a θ)).tsum_eq.symm
  rw [he]
  refine ⟨(sum_mean g hi hn (fun s =>
    sum_le_hasSum s (fun p _ => integral_nonneg (hn p)) hsum)).1, ?_⟩
  have hn' (i θ) : ‖g i θ‖ = g i θ := Real.norm_of_nonneg (hn i θ)
  exact (integral_tsum_of_summable_integral_norm hi
    (by simpa only [hn'] using hsum.summable)).symm.trans hsum.tsum_eq

theorem base_scale : P.W = P.k^n * vol P.B := by
  change (volume (P.k • P.B)).toReal = _
  rw [Measure.addHaar_smul_of_nonneg volume P.hk.le, finrank_euclideanSpace, Fintype.card_fin,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg P.hk.le _)]
  rfl

theorem volume_box : P.V = vol P.B * P.R ^ r := by
  let A := (WithLp.toLp 2 : (Fin n → ℝ) → X n) ⁻¹' P.B
  let J := Set.pi Set.univ (fun _ : Fin r => Ioo 0 P.R)
  have ha : MeasurableSet A := P.ho.measurableSet.preimage (PiLp.volume_preserving_toLp _).measurable
  have hj : MeasurableSet J := MeasurableSet.univ_pi (fun _ => measurableSet_Ioo)
  have h1 := volume_preserving_arrowCongr' (finSumFinEquiv (m := n) (n := r)).symm
    (MeasurableEquiv.refl ℝ) (MeasurePreserving.id _)
  have h2 := volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin n ⊕ Fin r => ℝ)
  have h3 := (h2.comp (h1.comp (PiLp.volume_preserving_ofLp _))).measure_preimage
    (ha.prod hj).nullMeasurableSet
  have h4 : volume (productBox P.B r P.R) = (volume.prod volume) (A ×ˢ J) := by
    refine Eq.trans (congrArg volume ?_) h3
    ext x
    change _ ↔ (fun j => x (Fin.castAdd r j)) ∈ A ∧ (fun j => x (Fin.natAdd n j)) ∈ J
    simp [A,J,productBox]
  have h5 : volume A = volume P.B :=
    (PiLp.volume_preserving_toLp _).measure_preimage P.ho.measurableSet.nullMeasurableSet
  have h6 : volume J = ENNReal.ofReal P.R ^ r := by
    rw [show volume J = ∏ _ : Fin r, volume (Ioo 0 P.R) from
      Measure.pi_pi (fun _ : Fin r => volume) (fun _ => Ioo 0 P.R)]
    simp [Real.volume_Ioo]
  rw [V, vol, h4, Measure.prod_prod, h5, h6, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal P.hR.le]
  rfl

def modes (T : ∀ θ, Expansion P.q (P.energy θ)) : Modes P where
  volume_eq := by rw [P.volume_box, P.base_scale, Q, mul_pow, pow_add]; ring
  trials := T
  low := P.low
  mem := P.low_mem
  integrable := fun a => (P.average_low a).1
  unfold_low := fun a _ => (P.average_low a).2
end Drum


theorem shell_vol (r : ℕ) (hr : 2 ≤ r) {t : ℝ} (ht : 0 < t) (a : ℝ) :
    vol (shellSet t a r) = (2*Real.pi)^r * L r *
      (max (1+8*t-a) 0 ^ ((r : ℝ)/2) - max (1-5*t-a) 0 ^ ((r : ℝ)/2)) := by
  let A := sublevel r (1+8*t-a)
  let B := strictSub r (1-5*t-a)
  have hA : MeasurableSet A :=
    measurableSet_le (by fun_prop : Measurable fun x : X r => ‖x‖^2) measurable_const
  have hB : MeasurableSet B :=
    measurableSet_lt (by fun_prop : Measurable fun x : X r => ‖x‖^2) measurable_const
  have h1 := (indicatorTest A hA (1+8*t-a) (fun x h => h)).integrable
  have h2 := (indicatorTest B hB (1-5*t-a) (fun x h => le_of_lt h)).integrable
  have he : (shellSet t a r).indicator (fun _ => (1 : ℝ)) =
      fun x => A.indicator (fun _ => (1 : ℝ)) x - B.indicator (fun _ => (1 : ℝ)) x := by
    funext x
    simp only [indicator_apply, A, B, sublevel, strictSub, shellSet, mem_ofPred_eq]
    split_ifs <;> norm_num1
    all_goals grind
  have h := congrArg (fun f : X r → ℝ => ∫ x, f x) he
  rw [integral_sub h1 h2, integral_indicator hA, integral_indicator hB,
    integral_indicator (shell_meas t a r)] at h
  simp only [setIntegral_const, smul_eq_mul, mul_one] at h
  change vol _ = vol A - vol B at h
  rw [h, sublevel_vol r hr, strict_vol r hr, mul_sub]

theorem shell_planar {t : ℝ} (ht : 0 < t) (a : ℝ) :
    vol (shellSet t a 2) ≤ (2*Real.pi)^2 * L 2 * (13*t) := by
  rw [shell_vol 2 le_rfl ht]
  have h : 0 < L 2 := weyl_pos _ le_rfl
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  norm_num
  constructor <;> linarith [le_max_left (1 - 5*t - a) 0, le_max_right (1 - 5*t - a) 0]

open Classical
namespace Modes
variable {P : Drum n r} (M : Modes P)

def retained (e t : ℝ) (θ : Torus r) :=
  (M.low (1+8*t) θ).filter (fun i => radiusOK r e (P.eig i.1) ∧ 1-5*t ≤ P.energy θ i)

def planarRows (t : ℝ) (j : ℕ) (θ : Torus r) :=
  (M.low (1+8*t) θ).filter (fun i => i.1 = j ∧ 1-5*t ≤ P.energy θ i)

theorem planarRows_mean {t : ℝ} (_ht : 0 < t) (j : ℕ) :
    Integrable (fun θ => ((M.planarRows t j θ).card : ℝ)) ∧
    (∫ θ, ((M.planarRows t j θ).card : ℝ)) =
      P.Q / (2*Real.pi)^r * vol (shellSet t (P.eig j) r) := by
  have htest := indicatorTest (shellSet t (P.eig j) r) (shell_meas _ _ _)
    (1 + 8*t - P.eig j) (fun _ h => le_sub_iff_add_le.mpr h.2)
  have h := P.periodize htest (fun θ => ((M.planarRows t j θ).card : ℝ)) (fun θ => by
    have he : ((M.planarRows t j θ).card : ℝ) = occupancy (M.planarRows t j θ) j := by
      unfold occupancy
      rw [Finset.filter_true_of_mem]
      exact fun _ ha => (Finset.mem_filter.mp ha).2.1
    rw [he]
    refine occupancy_sum _ _ _ _ (fun l => ?_)
    simp [planarRows, M.mem, Drum.energy, shellSet, add_comm (P.eig j), and_comm])
  simpa only [integral_indicator (shell_meas _ _ _), setIntegral_const, smul_eq_mul,
    mul_one, Measure.real, vol] using h

theorem planarRows_le {t : ℝ} (ht : 0 < t) (hr : r = 2) (j : ℕ) :
    (∫ θ, ((M.planarRows t j θ).card : ℝ)) ≤ P.Q * 13 * L 2 * t := by
  rw [(M.planarRows_mean ht j).2]
  subst r
  refine (mul_le_mul_of_nonneg_left (shell_planar ht (P.eig j))
    (div_nonneg P.Qpos.le (by positivity))).trans_eq ?_
  field_simp

def nearIndices (P : Drum n r) (e : ℝ) :=
  (P.eig_finite (1+e)).toFinset.filter fun j => r = 2 ∧ 1-e ≤ P.eig j

theorem near_mem (e : ℝ) (j : ℕ) :
    j ∈ nearIndices P e ↔ r = 2 ∧ |P.eig j - 1| ≤ e := by
  simp only [nearIndices, Finset.mem_filter, Set.Finite.mem_toFinset, mem_ofPred_eq, abs_le]
  constructor
  · rintro ⟨h,h',h''⟩
    exact ⟨h', by linarith, by linarith⟩
  · rintro ⟨h,h',h''⟩
    exact ⟨by linarith, h, by linarith⟩

def remove {e t : ℝ} (ht : admissible e t) : Removal M e t where
  out := M.retained e t
  out_mem := fun θ i => by rw [retained, Finset.mem_filter, M.mem]; tauto
  I := nearIndices P e
  near := fun j hj => ((near_mem e j).mp hj).2
  only := fun h => Finset.eq_empty_iff_forall_notMem.mpr fun j hj =>
    h ((near_mem e j).mp hj).1
  extra := M.planarRows t
  extra_cover := by
    intro θ i hi hj hh
    have hlo : 1-5*t ≤ P.energy θ i := by linarith [ht.1]
    have hno : ¬ radiusOK r e (P.eig i.1) :=
      fun hok => hh (Finset.mem_filter.mpr ⟨(M.mem _ _ _).mpr hj, hok, hlo⟩)
    unfold radiusOK at hno
    push Not at hno
    have hup : P.eig i.1 ≤ 1 + 8*t :=
      (le_add_of_nonneg_right (sq_nonneg _)).trans hj
    refine ⟨i.1, (near_mem _ _).mpr ⟨hno.1, abs_le.mpr ⟨?_,?_⟩⟩,
      Finset.mem_filter.mpr ⟨(M.mem _ _ _).mpr hj, rfl, hlo⟩⟩
    · linarith [hno.2]
    · linarith [ht.2.2, ht.1]
  meas := fun j _ => (M.planarRows_mean ht.1 j).1
  planar := fun j hj => M.planarRows_le ht.1 ((near_mem _ _).mp hj).1 j
end Modes

end Packing.Product
