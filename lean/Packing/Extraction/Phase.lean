-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Spectral projections and disjoint extraction in Section 7.
module
public import Packing.Core

@[expose] public noncomputable section
open Bornology Filter MeasureTheory Set HeatDomain TauCeti TauCeti.Manifold
open PaperLib.RiemannianGeometry
open scoped InnerProductSpace RealInnerProductSpace Topology ENNReal Function
namespace Packing.Extraction
variable {d m : ℕ} {U V : Set (X d)} {s t k : ℝ}

def gauss (U : Set (X d)) (p : X d) (s : ℝ) :=
  ∫ x in U, heatKernel s (x - p)

/-- Carbotti–Cito–La Manna–Pallara, arXiv:2312.05146v2, (2.6) in translated
and rescaled coordinates. In this normalization the variance is 2s. -/
def FaberKrahn (d : ℕ) (g : ℝ → ℝ) : Prop :=
  ∀ {U : Set (X d)} (h : RegularData U) (p : X d) (s : ℝ), 0 < s →
  ∀ v : W1p0 volume h.opens 2,
    g (gauss U p s) * (∫ x in U, heatKernel s (x - p) *
      (W1p.value (v : W1p volume h.opens 2) x) ^ 2) ≤
    s * (2 * ∫ x in U, heatKernel s (x - p) *
      ‖W1p.gradient (v : W1p volume h.opens 2) x‖ ^ 2)

/-- Distribution function of the standard one-dimensional Gaussian. -/
def gaussianCDF (x : ℝ) := ∫ z in Iio x, heatKernel (1/2) z

/-- Half-space profile facts from CCLP Prop. 2.4 and its proof on pp. 8–9.
The threshold, as opposed to the probability, is the convexity variable. -/
structure Profile (g : ℝ → ℝ) : Prop where
  nonneg : ∀ x ∈ Ioo (0 : ℝ) 1, 0 ≤ g x
  anti : AntitoneOn g (Ioo 0 1)
  localLip : ∀ a b : ℝ, 0 < a → b < 1 → a ≤ b →
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |g x - g y| ≤ L * |x - y|
  halfspaces : (∀ x, gaussianCDF x ∈ Ioo (0 : ℝ) 1) ∧
    StrictAnti (g ∘ gaussianCDF) ∧ ConvexOn ℝ univ (g ∘ gaussianCDF)

/-- Beck–Jerison, arXiv:2102.00571v1, Thm. 3.3 (Beckner–Kenig–Pipher). -/
def Complementary (g : ℝ → ℝ) : Prop :=
  ∀ m ∈ Ioo (0 : ℝ) 1, 2 ≤ g m + g (1-m)

/-- Convexity in the threshold gives the small-mass cutoff without
assuming any quantitative asymptotic formula for g. -/
theorem Profile.small {g : ℝ → ℝ} (h : Profile g) :
    ∃ b ∈ Ioo (0 : ℝ) 1, 2 ≤ g b := by
  let Φ := gaussianCDF
  obtain ⟨hΦ,hdec,hcv⟩ := h.halfspaces
  let f := g ∘ Φ
  have hpos : 0 < f 0 - f 1 := sub_pos.mpr (hdec zero_lt_one)
  let a := 2 / (f 0 - f 1)
  have ha : 0 < a := by unfold a; positivity
  refine ⟨Φ (-a), hΦ _, ?_⟩
  have hsum : 1 / (1+a) + a / (1+a) = 1 := by field_simp
  have hcv' := hcv.2 (mem_univ (-a)) (mem_univ 1)
    (by positivity : 0 ≤ 1 / (1+a)) (by positivity : 0 ≤ a / (1+a)) hsum
  change f (_ • (-a) + _ • (1 : ℝ)) ≤ _ • f (-a) + _ • f 1 at hcv'
  simp only [smul_eq_mul, show 1 / (1+a) * -a + a / (1+a) * 1 = 0 by ring] at hcv'
  have he : a * (f 0 - f 1) = 2 := div_mul_cancel₀ _ hpos.ne'
  field_simp at hcv'
  change 2 ≤ f (-a)
  have hf : 0 ≤ f 0 := h.nonneg _ (hΦ _)
  nlinarith

theorem profile_pair {g : ℝ → ℝ} (h : Profile g) (hc : Complementary g) :
    ∃ C : ℝ, 0 < C ∧ ∀ m ∈ Ioo (0 : ℝ) 1, ∀ n ∈ Ioo (0 : ℝ) 1,
      ∀ e : ℝ, 0 ≤ e → m+n ≤ 1+e → 2 - C*e ≤ g m + g n := by
  obtain ⟨b, hb, hg⟩ := h.small
  obtain ⟨L,hL,hlip⟩ := h.localLip (b/2) (1-b/2)
    (by linarith [hb.1]) (by linarith [hb.1]) (by linarith [hb.2])
  let C := L + 4/b
  have hb0 := hb.1
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  intro m hm n hn e he hsum
  have hce := mul_nonneg hC.le he
  have hmn := h.nonneg _ hm
  have hnn := h.nonneg _ hn
  by_cases hm' : m ≤ b
  · linarith [h.anti hm hb hm']
  by_cases hn' : n ≤ b
  · linarith [h.anti hn hb hn']
  by_cases he' : b/2 ≤ e
  · have h4 : 4/b * (b/2) = 2 := by field_simp; ring
    have h4' : 4/b ≤ C := by unfold C; linarith
    linarith [mul_le_mul h4' he' (by positivity) hC.le]
  have hmc : 1-m ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hm.2], by linarith [hm.1]⟩
  have hcomp := hc m hm
  by_cases hne : n ≤ 1-m
  · linarith [h.anti hn hmc hne]
  have hl := hlip (1-m) ⟨by linarith, by linarith⟩ n ⟨by linarith, by linarith⟩
  rw [abs_of_neg (by linarith : 1-m-n < 0)] at hl
  have hLC : L ≤ C := le_add_of_nonneg_right (by positivity)
  linarith [le_abs_self (g (1-m) - g n), mul_le_mul_of_nonneg_left
    (show -(1-m-n) ≤ e by linarith) hL, mul_le_mul_of_nonneg_right hLC he]

/-- Integrate the logarithmic inequality using an explicit correction.
The two dimensionless errors cost a bounded total independent of a and T. -/
theorem product_growth {A B : ℝ → ℝ} {a T C : ℝ}
    (ha : 0 < a) (haT : a ≤ T) (hC : 0 ≤ C)
    (h : ∀ x ∈ Icc a T, 0 < A x ∧ 0 < B x ∧
      ∃ u v, HasDerivAt A u x ∧ HasDerivAt B v x ∧
        2 - C * (a/x + x/T) ≤ x * (u / A x + v / B x)) :
    A a * B a ≤ Real.exp (2*C) * (a/T)^2 * (A T * B T) := by
  have hT := ha.trans_le haT
  let f := fun x => Real.log (A x) + Real.log (B x) - 2 * Real.log x -
      C * (a/x - x/T)
  have hd (x) (hx : x ∈ Icc a T) : ∃ v, HasDerivAt f v x ∧ 0 ≤ v := by
    obtain ⟨hA,hB,u,v,du,dv,hineq⟩ := h x hx
    have hx0 := ha.trans_le hx.1
    have dx := hasDerivAt_id' x
    refine ⟨_, (((du.log hA.ne').add (dv.log hB.ne')).sub
      ((dx.log hx0.ne').const_mul 2)).sub
        ((((hasDerivAt_const x a).div dx hx0.ne').sub (dx.div_const T)).const_mul C), ?_⟩
    apply nonneg_of_mul_nonneg_right _ hx0
    convert sub_nonneg.mpr hineq using 1
    field_simp
    ring
  have hmono : MonotoneOn f (Icc a T) :=
    monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun x hx => (hd x hx).choose_spec.1.continuousAt.continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx)).choose_spec.1.differentiableAt.differentiableWithinAt)
      (fun x hx => by
        obtain ⟨v,hv,hv0⟩ := hd x (interior_subset hx)
        rwa [hv.deriv])
  have hi := hmono (left_mem_Icc.mpr haT) (right_mem_Icc.mpr haT) haT
  dsimp only [f] at hi
  rw [div_self ha.ne', div_self hT.ne'] at hi
  obtain ⟨haA,haB,_⟩ := h a (left_mem_Icc.mpr haT)
  obtain ⟨hTA,hTB,_⟩ := h T (right_mem_Icc.mpr haT)
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul haA.ne' haB.ne', Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_exp, Real.log_pow,
    Real.log_div ha.ne' hT.ne', Real.log_mul hTA.ne' hTB.ne']
  norm_num
  linarith [mul_nonneg hC (div_nonneg ha.le hT.le)]


open Metric

theorem gauss_int (p : X d) (hs : 0 < s) :
    Integrable (fun x => heatKernel s (x-p)) := by
  simpa only [← heatKernel_neg s (_ - p), neg_sub] using free_integrable hs p

theorem gauss_full (p : X d) (hs : 0 < s) :
    (∫ x, heatKernel s (x-p)) = 1 := by
  rw [integral_sub_right_eq_self (heatKernel s) p, integral_heatKernel hs]

theorem gauss_bounds (h : RegularData U) (p : X d) (hs : 0 < s) :
    gauss U p s ∈ Ioo (0 : ℝ) 1 := by
  have hp (V : Set (X d)) (hv : 0 < volume V) : 0 < gauss V p s := by
    apply (setIntegral_pos_iff_support_of_nonneg_ae
      (Eventually.of_forall fun x => (heatKernel_pos hs (x-p)).le)
      (gauss_int p hs).integrableOn).mpr
    exact hv.trans_le (measure_mono fun x hx => ⟨(heatKernel_pos hs _).ne',hx⟩)
  have : Nonempty (Fin d) := ⟨⟨0,h.dim⟩⟩
  have hne : (closure U)ᶜ.Nonempty := by
    rw [nonempty_compl]
    intro he
    exact (not_compactSpace_iff.mpr (inferInstance : NoncompactSpace (X d)))
      ⟨by rw [← he]; exact h.compact⟩
  have hc := hp Uᶜ ((isClosed_closure.isOpen_compl.measure_pos volume hne).trans_le
    (measure_mono (compl_subset_compl.mpr subset_closure)))
  refine ⟨hp U (h.isOpen.measure_pos volume h.nonempty), ?_⟩
  have he := integral_add_compl h.isOpen.measurableSet (gauss_int p hs)
  rw [gauss_full p hs] at he
  unfold gauss at *
  linarith

theorem shift_open (hU : IsOpen U) (b : X d) : IsOpen (shift U b) :=
  hU.preimage (continuous_id.sub continuous_const)

theorem shift_vol (U : Set (X d)) (b : X d) : Packing.vol (shift U b) = Packing.vol U := by
  simp only [Packing.vol, shift, sub_eq_add_neg]
  exact congrArg ENNReal.toReal (measure_preimage_add_right volume (-b) U)

theorem gauss_shift (hU : IsOpen U) (p b : X d) (s : ℝ) :
    gauss U (p-b) s = gauss (shift U b) p s := by
  unfold gauss
  rw [← integral_indicator hU.measurableSet, ← integral_indicator (shift_open hU b).measurableSet,
    ← integral_sub_right_eq_self (U.indicator (fun x => heatKernel s (x - (p-b)))) b]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x - b ∈ U
  · rw [indicator_of_mem hx, indicator_of_mem (show x ∈ shift U b from hx), sub_sub_sub_cancel_right]
  · rw [indicator_of_notMem hx, indicator_of_notMem (show x ∉ shift U b from hx)]

theorem gauss_pair (hV : IsOpen V) (p : X d) (hs : 0 < s) :
    gauss U p s + gauss V p s ≤ 1 + gauss (U ∩ V) p s := by
  have hfi := gauss_int p hs
  have he := integral_inter_add_sdiff hV.measurableSet (hfi.integrableOn (s := U))
  have hf := integral_add_compl hV.measurableSet hfi
  rw [gauss_full p hs] at hf
  have hi := setIntegral_mono_set (hfi.integrableOn (s := Vᶜ))
    (Eventually.of_forall fun x => (heatKernel_pos hs _).le)
    (Eventually.of_forall (fun x (hx : x ∈ U \ V) => hx.2))
  unfold gauss
  linarith

def tailC (d : ℕ) : ℝ := 8 * 2 ^ ((d : ℝ) / 2)
def peak (d : ℕ) (s : ℝ) : ℝ := (4 * Real.pi * s) ^ (-(d : ℝ)/2)

theorem tail_majorant {r : ℝ} (hr : 0 < r) (hs : 0 < s) (z : X d) (hz : r ≤ ‖z‖) :
    heatKernel s z ≤ tailC d * (s / r^2) * heatKernel (2*s) z := by
  have h1 : Real.exp (-(‖z‖^2 / (8*s))) ≤ 8*s / r^2 := by
    rw [Real.exp_neg, inv_le_comm₀ (by positivity) (by positivity), inv_div]
    exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ hr.le hz 2) (by positivity)).trans
      (by linarith [Real.add_one_le_exp (‖z‖^2 / (8*s))])
  simp only [heatKernel_apply, X, Space, finrank_euclideanSpace_fin, tailC]
  rw [show -‖z‖ ^ 2 / (4*s) = -(‖z‖^2 / (8*s)) + -‖z‖ ^ 2 / (4*(2*s)) by ring,
    Real.exp_add, show 4*Real.pi*(2*s) = 2*(4*Real.pi*s) by ring,
    Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (by positivity)]
  calc
    _ ≤ (4*Real.pi*s) ^ (-(d:ℝ)/2) *
        (8*s/r^2 * Real.exp (-‖z‖ ^ 2 / (4*(2*s)))) := by gcongr
    _ = _ := by
      rw [neg_div, Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
      field_simp

theorem gauss_tail (p : X d) {r : ℝ} (hr : 0 < r) (hs : 0 < s) :
    gauss (ball p r)ᶜ p s ≤ tailC d * (s / r^2) := by
  have ht : 0 < 2*s := by positivity
  have hc : 0 ≤ tailC d * (s / r^2) := by unfold tailC; positivity
  have hi := (gauss_int p ht).const_mul (tailC d * (s / r^2))
  refine (setIntegral_mono_on (gauss_int p hs).integrableOn hi.integrableOn
    measurableSet_ball.compl (fun x hx => tail_majorant hr hs (x-p)
      (by rw [← dist_eq_norm]; exact not_lt.mp hx))).trans ?_
  refine (setIntegral_le_integral hi (Eventually.of_forall fun x =>
    mul_nonneg hc (heatKernel_pos ht _).le)).trans ?_
  rw [integral_const_mul, gauss_full p ht, mul_one]

theorem gauss_local (U : Set (X d)) (p : X d) {r : ℝ} (hr : 0 < r) (hs : 0 < s) :
    gauss U p s ≤ peak d s * Packing.vol (U ∩ ball p r) + tailC d * (s / r^2) := by
  unfold gauss
  have hi := gauss_int p hs
  rw [← integral_inter_add_sdiff (t := ball p r) measurableSet_ball hi.integrableOn]
  have : IsFiniteMeasure (volume.restrict (U ∩ ball p r)) :=
    ⟨by rw [Measure.restrict_apply_univ]
        exact ((isBounded_ball.subset inter_subset_right).measure_lt_top)⟩
  apply add_le_add
  · refine (integral_mono hi.integrableOn (integrable_const (peak d s))
      (fun x => by simpa only [peak,X,Space,finrank_euclideanSpace_fin]
                      using heatKernel_le hs (x-p))).trans ?_
    rw [setIntegral_const, smul_eq_mul, mul_comm]
    exact le_rfl
  · exact (setIntegral_mono_set hi.integrableOn
      (Eventually.of_forall fun x => (heatKernel_pos hs _).le)
      (Eventually.of_forall (fun x (hx : x ∈ U \ ball p r) => hx.2))).trans (gauss_tail p hr hs)


/-- The closed band through E, including all ties. -/
theorem finite_band (h : RegularData U) (E : ℝ) :
    {j | eigenvalue U j ≤ E}.Finite := by
  have ht := eigenvalue_atTop h.dim h.isOpen h.nonempty h.bounded.measure_lt_top.ne
  obtain ⟨n,hn⟩ := (ht.eventually_gt_atTop E).exists_forall_of_atTop
  exact (Set.finite_Iio n).subset fun j hj => lt_of_not_ge fun h' => (hn j h').not_ge hj

def band (h : RegularData U) (E : ℝ) : Finset ℕ := (finite_band h E).toFinset

@[simp] theorem mem_band {h : RegularData U} {i : ℕ} {E : ℝ} :
    i ∈ band h E ↔ eigenvalue U i ≤ E := Set.Finite.mem_toFinset _

theorem count_band (h : RegularData U) (E : ℝ) : N U E = ((band h E).card : ℝ) := by
  rw [N, HeatDomain.count, ite_eq_right h.nonempty.ne_empty, Set.ncard_eq_toFinset_card _ (finite_band h E)]
  rfl

section Modes
variable {h : RegularData U} (M : Modes h) (S : Finset ℕ) (p : X d)

def diagSq (x : X d) : ℝ := ∑ i ∈ S, (M.φ i x)^2

def radius (x : X d) : ℝ := Real.sqrt (diagSq M S x)

theorem diag_nonneg (x : X d) : 0 ≤ diagSq M S x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem radius_sq (x : X d) : (radius M S x)^2 = diagSq M S x :=
  Real.sq_sqrt (diag_nonneg _ _ _)

theorem radius_continuous : ContinuousOn (radius M S) U :=
  (continuousOn_finsetSum _ fun i _ => (M.smooth i).continuousOn.pow 2).sqrt

/-- Choose the linear combination attaining the norm of point evaluation. -/
def pointVector : HilbertOn U := ∑ i ∈ S, M.φ i p • M.b i

theorem pointVector_norm : ‖pointVector M S p‖^2 = diagSq M S p := by
  rw [← real_inner_self_eq_norm_sq, pointVector, M.b.orthonormal.inner_sum]
  simp [diagSq,sq]

def wave (s : ℝ) := LowModes.evol M.b (eigenvalue U) S s (pointVector M S p)
def phase (s : ℝ) := ∫ x in U, heatKernel s (x-p) * (max (wave M S p s x) 0)^2

theorem phase_deriv (hs : 0 < s) {g : ℝ → ℝ} (hf : FaberKrahn d g) :
    ∃ u, HasDerivAt (phase M S p) u s ∧ 0 ≤ u ∧
      g (gauss U p s) * phase M S p s ≤ s * u := by
  obtain ⟨v,hv,hd⟩ := M.evolution_phase_energy S (pointVector M S p) hs p
  refine ⟨_,hd, mul_nonneg (by norm_num) (integral_nonneg fun x =>
    mul_nonneg (heatKernel_pos hs _).le (sq_nonneg _)), ?_⟩
  refine le_trans (le_of_eq ?_) (hf h p s hs v)
  apply congrArg (g (gauss U p s) * ·)
  apply integral_congr_ae
  filter_upwards [hv] with x hx
  simp only [hx,wave]

theorem field_l2 (s : ℝ) : IntegrableOn (fun x => (wave M S p s x)^2) U := by
  have he : baseMeasure U = volume.restrict U := by rw [baseMeasure, flat_volume]
  exact (Lp.memLp (wave M S p s)).integrable_sq.mono_measure he.ge

theorem phase_majorant (hs : 0 < s) (x : X d) :
    heatKernel s (x-p) * (max (wave M S p s x) 0)^2 ≤ peak d s * (wave M S p s x)^2 := by
  have hp : heatKernel s (x-p) ≤ peak d s := by
    simpa only [X,Space,finrank_euclideanSpace_fin,peak] using heatKernel_le hs (x-p)
  apply mul_le_mul hp _ (sq_nonneg _) ((heatKernel_pos hs _).le.trans hp)
  rcases le_total 0 (wave M S p s x) with h0|h0
  · rw [max_eq_left h0]
  · rw [max_eq_right h0, zero_pow two_ne_zero]; exact sq_nonneg _

theorem phase_integrable (hs : 0 < s) :
    IntegrableOn (fun x => heatKernel s (x-p) * (max (wave M S p s x) 0)^2) U := by
  have he : baseMeasure U = volume.restrict U := by rw [baseMeasure, flat_volume]
  have hw := (Lp.aestronglyMeasurable (wave M S p s)).mono_measure he.ge
  refine ((field_l2 M S p s).const_mul (peak d s)).mono'
    ((gauss_int p hs).integrableOn.aestronglyMeasurable.mul
      ((hw.sup aestronglyMeasurable_const).pow 2)) (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (heatKernel_pos hs _).le (sq_nonneg _))]
  exact phase_majorant M S p hs x

theorem phase_upper (hs : 0 < s) (hS : ∀ i ∈ S, s * eigenvalue U i ≤ 1) :
    phase M S p s ≤ peak d s * (Real.exp 1)^2 * diagSq M S p := by
  have hw : ‖wave M S p s‖ ≤ Real.exp 1 * ‖pointVector M S p‖ := by
    refine LowModes.norm_le_of_coeff M.b S (LowModes.evol_mem _ _ _ _ _)
      (Real.exp_pos _).le fun i hi => ?_
    rw [wave, LowModes.inner_evol _ _ _ _ _ hi, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (hS i hi)) (abs_nonneg _)
  have hv : (∫ x in U, (wave M S p s x)^2) = ‖wave M S p s‖^2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    have he : baseMeasure U = volume.restrict U := by rw [baseMeasure, flat_volume]
    simp only [real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs]
    exact congrArg (fun μ => ∫ x, (wave M S p s x)^2 ∂μ) he.symm
  refine (integral_mono (phase_integrable M S p hs)
    ((field_l2 M S p s).const_mul (peak d s)) (phase_majorant M S p hs)).trans ?_
  rw [integral_const_mul, hv, mul_assoc, ← pointVector_norm, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw 2)
    (by unfold peak; positivity)


theorem phase_monotone {g : ℝ → ℝ} (hf : FaberKrahn d g) :
    MonotoneOn (phase M S p) (Ioi 0) := by
  have hd := fun s (hs : s ∈ Ioi (0:ℝ)) => phase_deriv M S p hs hf
  refine monotoneOn_of_deriv_nonneg (convex_Ioi _)
    (fun x hx => (hd x hx).choose_spec.1.continuousAt.continuousWithinAt)
    (fun x hx => (hd x (interior_subset hx)).choose_spec.1.differentiableAt.differentiableWithinAt)
    (fun x hx => ?_)
  obtain ⟨u,hu,h0,_⟩ := hd x (interior_subset hx)
  rwa [hu.deriv]

theorem field_near (hp : p ∈ U) {c : ℝ} (hc : c < diagSq M S p) :
    ∃ r : ℝ, 0 < r ∧ ball p r ⊆ U ∧ ∀ᶠ t in 𝓝 (0:ℝ),
      ∀ᵐ x ∂volume.restrict (ball p r), c ≤ wave M S p t x := by
  let a := fun i => ⟪M.b i, pointVector M S p⟫_ℝ
  let f := fun z : ℝ × X d => M.field S a z.1 z.2
  have hf : ContinuousAt f (0,p) := by
    refine ContinuousOn.continuousAt (s := (univ : Set ℝ) ×ˢ U)
      (continuousOn_finsetSum _ fun i _ => ?_)
      (prod_mem_nhds_iff.mpr ⟨univ_mem,h.isOpen.mem_nhds hp⟩)
    exact (((continuous_fst.mul continuous_const).rexp.mul continuous_const).continuousOn).mul
      ((M.smooth i).continuousOn.comp continuous_snd.continuousOn (fun _ hz => hz.2))
  have he : f (0,p) = diagSq M S p := by
    apply Finset.sum_congr rfl
    intro i hi
    have hai : a i = M.φ i p :=
      M.b.orthonormal.inner_right_sum (fun j => M.φ j p) hi
    simp [Modes.coeff, hai, sq]
  have hm := hf.preimage_mem_nhds (Ioi_mem_nhds (he.symm ▸ hc : c < f (0,p)))
  obtain ⟨u,hu,v,hv,hsub⟩ := mem_nhds_prod_iff.mp hm
  obtain ⟨r,hr,hrv⟩ := Metric.mem_nhds_iff.mp (inter_mem hv (h.isOpen.mem_nhds hp))
  have hrU := hrv.trans inter_subset_right
  refine ⟨r,hr,hrU,?_⟩
  filter_upwards [hu] with t ht
  filter_upwards [ae_restrict_mem measurableSet_ball,
    (M.evolution_field S (pointVector M S p) t).filter_mono
      (ae_mono (Measure.restrict_mono hrU le_rfl))] with x hx heq
  rw [wave,heq]
  exact le_of_lt (show c < f (t,x) from hsub ⟨ht,(hrv hx).1⟩)

theorem phase_lower (hp : p ∈ U) (hs : 0 < s) {g : ℝ → ℝ} (hf : FaberKrahn d g) :
    diagSq M S p ^ 2 ≤ phase M S p s := by
  by_cases h0 : diagSq M S p = 0
  · rw [h0,zero_pow two_ne_zero]
    exact integral_nonneg fun x => mul_nonneg (heatKernel_pos hs _).le (sq_nonneg _)
  have hpos := (diag_nonneg M S p).lt_of_ne (Ne.symm h0)
  apply le_of_tendsto ((show Tendsto (fun x : ℝ => x) (𝓝[<] (diagSq M S p))
    (𝓝 (diagSq M S p)) from tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).pow 2)
  filter_upwards [Ioo_mem_nhdsLT hpos] with c hc
  obtain ⟨r,hr,hrU,hn⟩ := field_near M S p hp hc.2
  have hlim : Tendsto (fun t => c^2 * (1 - tailC d * (t / r^2))) (𝓝[>] (0 : ℝ)) (𝓝 (c^2)) := by
    have hh := (show Continuous (fun t : ℝ => c^2 * (1 - tailC d * (t / r^2))) by fun_prop)
    simpa using (hh.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  apply le_of_tendsto hlim
  filter_upwards [Ioo_mem_nhdsGT hs, hn.filter_mono nhdsWithin_le_nhds] with t ht hnear
  have he := integral_add_compl (measurableSet_ball (x := p) (ε := r)) (gauss_int p ht.1)
  rw [gauss_full _ ht.1] at he
  refine le_trans ?_ (phase_monotone M S p hf ht.1 hs ht.2.le)
  have hi := phase_integrable M S p ht.1
  calc
    _ ≤ c^2 * gauss (ball p r) p t := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      have htail := gauss_tail p hr ht.1
      unfold gauss at *
      linarith
    _ ≤ ∫ x in ball p r, heatKernel t (x-p) * (max (wave M S p t x) 0)^2 := by
      unfold gauss
      rw [← integral_const_mul]
      refine integral_mono_ae ((gauss_int p ht.1).integrableOn.const_mul _)
        (hi.mono_set hrU) ?_
      filter_upwards [hnear] with x hx
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hc.1.le (hx.trans (le_max_left _ _)) 2) (heatKernel_pos ht.1 _).le
    _ ≤ _ := setIntegral_mono_set hi (Eventually.of_forall fun x =>
      mul_nonneg (heatKernel_pos ht.1 _).le (sq_nonneg _)) (Eventually.of_forall hrU)

end Modes
end Packing.Extraction
