-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - The product Fourier argument for the two direct estimates of Theorem 5.1.
module
public import Packing.Core
public import Packing.Product.Modes

@[expose] public noncomputable section
open MeasureTheory Set Filter
namespace Packing.Product
variable {n r m : ℕ}




/-- An equivalent envelope for the shifted shell estimate, expressed as a
single function to facilitate summing over arbitrary frequency sets. -/
def profile (r : ℕ) (t s : ℝ) : ℝ :=
  if r = 2 then 1 / (Real.sqrt s * (1 + Real.sqrt s)^3)
  else 1 / ((t+s)*(1+s))

theorem profile_nonneg (r : ℕ) {t s : ℝ} (ht : 0 < t) (hs : 0 ≤ s) :
    0 ≤ profile r t s := by unfold profile; split <;> positivity

theorem profile_torsion (r : ℕ) {t s : ℝ} (ht : 0 < t) (hs : 0 ≤ s) :
    profile r t s * s^2 ≤ 1 := by
  unfold profile
  split
  · rcases hs.eq_or_lt with h|h
    · simp [← h]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), one_mul, one_mul]
    calc
      s^2 = Real.sqrt s * Real.sqrt s ^ 3 := by
        rw [← pow_succ', show 3 + 1 = 2 * 2 by decide, pow_mul, Real.sq_sqrt hs]
      _ ≤ _ := by gcongr; linarith
  · rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), one_mul, one_mul]
    nlinarith

/-- A concave primitive controlling the planar profile. -/
def planarPrimitive (x : ℝ) := 2 * (1 - 1 / (1 + Real.sqrt x))

/-- In higher dimensions a logarithmic primitive suffices. -/
def logPrimitive (t x : ℝ) := 2 * (Real.log ((t+x)/(1+x)) - Real.log t)

theorem planar_increment {x y s : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ s)
    (hs : 0 < s) :
    1 / (Real.sqrt s * (1 + Real.sqrt s)^3) * (y-x) ≤
      planarPrimitive y - planarPrimitive x := by
  have hy0 := hx.trans hxy
  have ha := Real.sqrt_le_sqrt hxy
  have hb := Real.sqrt_le_sqrt hy
  have : 0 < Real.sqrt s := Real.sqrt_pos_of_pos hs
  have h : y-x = (Real.sqrt y - Real.sqrt x) * (Real.sqrt y + Real.sqrt x) := by
    nlinarith [Real.sq_sqrt hx, Real.sq_sqrt hy0]
  rw [h, div_mul_eq_mul_div, one_mul, planarPrimitive, planarPrimitive,
    show 2 * (1 - 1 / (1 + Real.sqrt y)) - 2 * (1 - 1 / (1 + Real.sqrt x)) =
      2 * (Real.sqrt y - Real.sqrt x) / ((1 + Real.sqrt y)*(1 + Real.sqrt x)) by
        field_simp; ring]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hd : 0 ≤ Real.sqrt y - Real.sqrt x := sub_nonneg.mpr ha
  calc
    _ ≤ (Real.sqrt y - Real.sqrt x) * (Real.sqrt s + Real.sqrt s) *
          ((1 + Real.sqrt s) * (1 + Real.sqrt s)) := by gcongr <;> linarith
    _ ≤ _ := by
      have h1 := mul_le_mul_of_nonneg_left (show (1 + Real.sqrt s)^2 ≤
        (1 + Real.sqrt s)^3 from pow_le_pow_right₀ (by linarith) (by decide))
        (show 0 ≤ 2 * (Real.sqrt y - Real.sqrt x) * Real.sqrt s by positivity)
      linarith only [h1]

theorem log_increment {t x y s : ℝ} (ht : 0 < t) (ht' : t ≤ 1/2)
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ s) :
    1 / ((t+s)*(1+s)) * (y-x) ≤ logPrimitive t y - logPrimitive t x := by
  have hy0 := hx.trans hxy
  have hs := hy0.trans hy
  have h1 : 0 < (t+x)/(1+x) := by positivity
  have h2 : 0 < (t+y)/(1+y) := by positivity
  have h := Real.log_le_sub_one_of_pos (div_pos h1 h2)
  rw [Real.log_div h1.ne' h2.ne'] at h
  unfold logPrimitive
  refine le_trans ?_ (show 2 * (1 - ((t+x)/(1+x)) / ((t+y)/(1+y))) ≤ _ by linarith)
  rw [div_mul_eq_mul_div, one_mul,
    show 2 * (1 - ((t+x)/(1+x)) / ((t+y)/(1+y))) =
      2 * (1-t) * (y-x) / ((1+x)*(t+y)) by field_simp; ring]
  have hxy' : 0 ≤ y - x := sub_nonneg.mpr hxy
  rw [mul_comm (t+s)]
  apply div_le_div₀
  · exact mul_nonneg (by linarith) hxy'
  · exact le_mul_of_one_le_left hxy' (by linarith)
  · positivity
  · gcongr; exact hxy.trans hy

def primitive (r : ℕ) (t x : ℝ) :=
  if r = 2 then planarPrimitive x else logPrimitive t x

theorem primitive_increment (r : ℕ) {t x y s : ℝ} (ht : 0 < t) (ht' : t ≤ 1/2)
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ s) :
    profile r t s * (y-x) ≤ primitive r t y - primitive r t x := by
  unfold primitive profile
  rcases (hx.trans (hxy.trans hy)).eq_or_lt with h|h
  · have h0 : x = y := by linarith
    simp [h0]
  split
  · exact planar_increment hx hxy hy h
  · exact log_increment ht ht' hx hxy hy

theorem log_ge_one {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) :
    1 ≤ Real.log (Real.exp 1 / t) := by
  rw [Real.log_div (Real.exp_pos _).ne' ht.ne', Real.log_exp]
  linarith [Real.log_nonpos ht.le ht']

theorem psi_pos (r : ℕ) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) : 0 < psi r t := by
  have hl := log_ge_one ht ht'
  unfold psi
  split
  · positivity
  · exact mul_pos ht (zero_lt_one.trans_le hl)

theorem primitive_rate (r : ℕ) {t x : ℝ} (ht : 0 < t) (ht' : t ≤ 1)
    (hx : 0 ≤ x) : psi r t * primitive r t x ≤ 2 * chordRate r t := by
  have hl := log_ge_one ht ht'
  unfold psi primitive chordRate
  split
  · unfold planarPrimitive
    nlinarith [mul_nonneg (Real.sqrt_nonneg t)
      (show 0 ≤ 1 / (1 + Real.sqrt x) by positivity)]
  · have h : Real.log ((t+x)/(1+x)) ≤ 0 :=
      Real.log_nonpos (by positivity) (div_le_one_of_le₀ (by linarith) (by positivity))
    have h' : logPrimitive t x ≤ 2 * Real.log (Real.exp 1 / t) := by
      rw [Real.log_div (Real.exp_pos _).ne' ht.ne', Real.log_exp]
      unfold logPrimitive
      linarith
    linarith only [mul_le_mul_of_nonneg_left h'
      (mul_pos ht (zero_lt_one.trans_le hl)).le]


/-- Discrete partial summation over the lattice in order of increasing radius.
Every finite subsum is bounded uniformly, even if radii coincide. -/
theorem ball_sum {ι : Type*} (r : ℕ) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/2)
    (s u : ι → ℝ) (hu : ∀ i, 0 ≤ u i)
    (ball : ∀ S : Finset ι, ∀ i, (∀ j ∈ S, s j ≤ s i) → ∑ j ∈ S, u j ≤ s i)
    (S : Finset ι) : ∑ i ∈ S, profile r t (s i) * u i ≤ primitive r t (∑ i ∈ S, u i) := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h|h
    · simp [h, primitive, planarPrimitive, logPrimitive]
    obtain ⟨i, hi, hmax⟩ := S.exists_max_image s h
    have hle := ball S i hmax
    have hsum := Finset.add_sum_erase S u hi
    have hc := primitive_increment r ht ht'
      (Finset.sum_nonneg (s := S.erase i) fun j _ => hu j)
      (show ∑ j ∈ S.erase i, u j ≤ ∑ j ∈ S, u j by linarith [hu i]) hle
    rw [show (∑ j ∈ S, u j) - (∑ j ∈ S.erase i, u j) = u i by linarith] at hc
    rw [← Finset.add_sum_erase S (fun j => profile r t (s j) * u j) hi]
    linarith only [hc, ih _ (Finset.erase_ssubset hi)]

theorem profile_chord {ι : Type*} (r : ℕ) {t B : ℝ} (ht : 0 < t)
    (ht' : t ≤ 1/2) (hB : 0 ≤ B) (s u : ι → ℝ) (hu : ∀ i, 0 ≤ u i)
    (ball : ∀ S : Finset ι, ∀ i, (∀ j ∈ S, s j ≤ s i) → ∑ j ∈ S, u j ≤ s i * B)
    (S : Finset ι) : psi r t * (∑ i ∈ S, profile r t (s i) * u i) ≤
      2 * chordRate r t * B := by
  classical
  rcases hB.eq_or_lt with h0|hpos
  · have hz (i) : u i = 0 := le_antisymm (by
      simpa [← h0] using ball {i} i (by simp)) (hu i)
    simp [hz, ← h0]
  have hv (i) := div_nonneg (hu i) hpos.le
  have hsum := ball_sum r ht ht' s (fun i => u i / B) hv (fun A i hi => by
    rw [← Finset.sum_div]
    exact (div_le_iff₀ hpos).mpr (ball A i hi)) S
  have ht1 : t ≤ 1 := by linarith
  have h := (mul_le_mul_of_nonneg_left hsum (psi_pos r ht ht1).le).trans
    (primitive_rate _ ht ht1 (Finset.sum_nonneg fun i _ => hv i))
  simp_rw [← mul_div_assoc, ← Finset.sum_div] at h
  rw [← mul_div_assoc] at h
  exact (div_le_iff₀ hpos).mp h

theorem profile_field {ι : Type*} (r : ℕ) {t T : ℝ} (ht : 0 < t)
    (s u : ι → ℝ) (hs : ∀ i, 0 ≤ s i) (hu : ∀ i, 0 ≤ u i)
    (zero : ∀ i, s i = 0 → u i = 0)
    (S : Finset ι) (h : (∑ i ∈ S, u i / (s i)^2) ≤ T) :
    ∑ i ∈ S, profile r t (s i) * u i ≤ T := by
  refine (Finset.sum_le_sum fun i _ => ?_).trans h
  rcases (hs i).eq_or_lt with hi|hi
  · simp [zero i hi.symm]
  rw [le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right (profile_torsion r ht hi.le) (hu i)]


/-- Tonelli in a form suitable for the phase average. Establish integrability
and a.e. summability from a uniform estimate on finite sums of integrals. -/
theorem sum_mean {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [Countable ι]
    (g : ι → Ω → ℝ) (h : ∀ i, Integrable (g i) μ) (hn : ∀ i x, 0 ≤ g i x)
    {K : ℝ} (hb : ∀ s : Finset ι, (∑ i ∈ s, ∫ x, g i x ∂μ) ≤ K) :
    Integrable (fun x => ∑' i, g i x) μ ∧
    (∫ x, ∑' i, g i x ∂μ) ≤ K ∧ ∀ᵐ x ∂μ, Summable (fun i => g i x) := by
  have hs := summable_of_sum_le (fun i => integral_nonneg (μ := μ) (hn i)) hb
  have he : (∫⁻ x, ∑' i, ENNReal.ofReal (g i x) ∂μ) ≠ ⊤ := by
    rw [lintegral_tsum (fun i => (h i).aemeasurable.ennreal_ofReal)]
    simpa only [fun i => ofReal_integral_eq_lintegral_ofReal (h i)
      (ae_of_all μ (hn i))] using hs.tsum_ofReal_ne_top
  have ha : ∀ᵐ x ∂μ, Summable (fun i => g i x) := by
    filter_upwards [ae_lt_top' (AEMeasurable.tsum (fun i =>
      (h i).aemeasurable.ennreal_ofReal)) he] with x hx
    simpa only [fun i => ENNReal.toReal_ofReal (hn i x)] using ENNReal.summable_toReal hx.ne
  refine ⟨⟨AEStronglyMeasurable.tsum (fun i => (h i).1), ?_⟩, ?_, ha⟩
  · rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x => tsum_nonneg (fun i => hn i x))]
    refine lt_of_eq_of_lt (lintegral_congr_ae ?_) he.lt_top
    filter_upwards [ha] with x hx using ENNReal.ofReal_tsum_of_nonneg (fun i => hn i x) hx
  · have hn' (i x) : ‖g i x‖ = g i x := Real.norm_of_nonneg (hn i x)
    rw [← integral_tsum_of_summable_integral_norm h (by simpa only [hn'] using hs)]
    exact hs.tsum_le_of_sum_le hb

end Packing.Product
