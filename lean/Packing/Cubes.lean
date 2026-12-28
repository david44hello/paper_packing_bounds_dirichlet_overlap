-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Packing.ScaleDeficit

@[expose] public noncomputable section
open MeasureTheory Bornology Filter Set Topology
open scoped Function
namespace Packing

open scoped Pointwise ENNReal
variable {d m : ℕ} {U : Set (X d)} {R k : ℝ}

theorem cube_open (d : ℕ) (R : ℝ) : IsOpen (cube d R) := by
  simp only [cube, ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (EuclideanSpace.proj i).continuous

theorem cube_nonempty (d : ℕ) (hR : 0 < R) : (cube d R).Nonempty := by
  refine ⟨WithLp.toLp 2 (fun _ => R/2), fun i => ?_⟩
  change 0 < R/2 ∧ R/2 < R
  constructor <;> linarith

theorem cube_bounded (d : ℕ) (R : ℝ) : IsBounded (cube d R) := by
  let K : Set (Fin d → ℝ) := Icc (fun _ => 0) (fun _ => R)
  let f : (Fin d → ℝ) → X d := WithLp.toLp 2
  have hc : IsCompact (f '' K) := isCompact_Icc.image (PiLp.continuous_toLp 2 _)
  exact hc.isBounded.subset fun x hx =>
    ⟨WithLp.ofLp x, ⟨fun i => (hx i).1.le, fun i => (hx i).2.le⟩, rfl⟩

theorem cube_vol (d : ℕ) (hR : 0 < R) : vol (cube d R) = R^d := by
  let K : Set (Fin d → ℝ) := univ.pi (fun _ => Ioo 0 R)
  have hm : MeasurableSet K := MeasurableSet.univ_pi fun _ => measurableSet_Ioo
  have he : cube d R = WithLp.ofLp ⁻¹' K := by ext x; simp [cube,K,Set.pi]
  rw [vol, he, (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage hm.nullMeasurableSet]
  have hh := Real.volume_pi_Ioo_toReal (a := fun _ : Fin d => (0 : ℝ))
    (b := fun _ => R) (fun _ => hR.le)
  simpa [K] using hh

theorem cube_dilate (d : ℕ) (hk : 0 < k) (R : ℝ) :
    dilate k (cube d R) = cube d (k*R) := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩ i
    exact ⟨mul_pos hk (hy i).1,mul_lt_mul_of_pos_left (hy i).2 hk⟩
  · intro hx
    refine ⟨k⁻¹ • x, fun i => ?_, smul_inv_smul₀ hk.ne' x⟩
    exact ⟨mul_pos (inv_pos.mpr hk) (hx i).1, (inv_mul_lt_iff₀ hk).mpr (hx i).2⟩

theorem loss_tends_zero (hd : 1 ≤ d) (ho : IsOpen U) (hb : IsBounded U) (hn : U.Nonempty) :
    Tendsto (HeatDomain.loss U) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨μ,hμ,hs,hr⟩ := HeatDomain.exists_resolution hd ho hn hb.measure_lt_top.ne
  have : IsFiniteMeasure μ := ⟨hμ.trans_lt hb.measure_lt_top⟩
  have hμpos : ∀ᵐ x ∂μ, 0 ≤ x := by rw [ae_iff]; simpa [Iio] using hs
  let F := fun s x : ℝ => (1+s*x)⁻¹
  have hlim : Tendsto (fun s => ∫ x, F s x ∂μ) (𝓝[>] 0) (𝓝 (HeatDomain.vol U)) := by
    have hint : HeatDomain.vol U = ∫ _ : ℝ, (1:ℝ) ∂μ := by
      simp [integral_const,Measure.real,hμ,HeatDomain.vol]
    rw [hint]
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => 1) _ _ (integrable_const _) _
    · exact Eventually.of_forall fun s => (by unfold F; fun_prop : Measurable (F s)).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with s hs'
      filter_upwards [hμpos] with x hx
      have h : 1 ≤ 1+s*x := le_add_of_nonneg_right (mul_nonneg (le_of_lt hs') hx)
      unfold F
      rw [Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (zero_lt_one.trans_le h))]
      exact inv_le_one_of_one_le₀ h
    · filter_upwards with x
      have hc : ContinuousAt (fun s => F s x) 0 := by unfold F; fun_prop (disch := norm_num)
      simpa [F] using hc.continuousWithinAt (s := Ioi 0) |>.tendsto
  have ht := hlim.const_sub (HeatDomain.vol U)
  rw [sub_self] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs'
  have he := hr s hs'
  unfold HeatDomain.recovered at he
  change HeatDomain.vol U - (∫ x, (1+s*x)⁻¹ ∂μ) = HeatDomain.loss U s
  rw [← he, sub_sub_cancel]

/-- A nonempty, positive-count witness at the first eigenvalue, including equality. -/
theorem unit_cube_witness (d : ℕ) (hd : 1 ≤ d) :
    IsOpen (cube d 1) ∧ IsBounded (cube d 1) ∧ vol (cube d 1) = 1 ∧
    1 ≤ N (cube d 1) (HeatDomain.eigenvalue (cube d 1) 0) := by
  have h := (count_iff hd (cube_open d 1) (cube_bounded d 1) (cube_nonempty d one_pos)
    (HeatDomain.eigenvalue (cube d 1) 0) 0).mpr le_rfl
  exact ⟨cube_open d _,cube_bounded d _,by simp [cube_vol d one_pos],by simpa using h⟩

end Packing
