-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - The moving sections and arbitrary Euclidean frames of sections 8 and 9.
module
public import Packing.Core

@[expose] public noncomputable section
open MeasureTheory Set Bornology Filter
open scoped Pointwise ENNReal Topology
namespace Packing.Boxes
variable {m : ℕ} {U : Set (X (m+1))} {v b k : ℝ}

/-- The first factor is the chosen vertical axis. The others give all the box axes. -/
abbrev Frame (m : ℕ) := WithLp 2 (ℝ × X m) ≃ₗᵢ[ℝ] X (m+1)

def coord (A : Frame m) : (ℝ × X m) ≃L[ℝ] X (m+1) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (X m)).symm.trans A.toContinuousLinearEquiv

def slice (A : Frame m) (U : Set (X (m+1))) (x : ℝ) : Set (X m) :=
  {y | coord A (x,y) ∈ U}

def heights (A : Frame m) (U : Set (X (m+1))) : Set ℝ :=
  {x | (slice A U x).Nonempty}

def axial (A : Frame m) (U : Set (X (m+1))) := volume.real (heights A U)

/-- Sorted side lengths, with actual minimum b. -/
structure Sides (m : ℕ) (b : ℝ) where
  side : Fin m → ℝ
  pos : 0 < b
  sorted : Monotone side
  least : IsLeast (range side) b

variable {A : Frame m} {D : Sides m b} {S : Set (X m)}

def Sides.size (D : Sides m b) := ∏ i, D.side i
def Sides.H (D : Sides m b) := D.size / b

lemma Sides.le (D : Sides m b) (i) : b ≤ D.side i := D.least.2 (mem_range_self i)
lemma Sides.size_pos (D : Sides m b) : 0 < D.size :=
  Finset.prod_pos fun i _ => D.pos.trans_le (D.le i)
lemma Sides.H_pos (D : Sides m b) : 0 < D.H := div_pos D.size_pos D.pos
lemma Sides.size_eq (D : Sides m b) : D.size = b * D.H :=
  (mul_div_cancel₀ D.size D.pos.ne').symm

/-- A translate, with no regularity assumption on the choice of its origin. -/
def Fits (D : Sides m b) (S : Set (X m)) : Prop :=
  ∃ t : Fin m → ℝ, ∀ y ∈ S, ∀ i, y i ∈ Icc (t i) (t i + D.side i)

/-- Convexity includes the empty section. -/
structure Layout (U : Set (X (m+1))) (v : ℝ) (A : Frame m) (D : Sides m b) : Prop where
  op : IsOpen U
  bd : IsBounded U
  ne : U.Nonempty
  sections : ∀ᵐ x, Convex ℝ (slice A U x) ∧ Fits D (slice A U x)
  fills : v * axial A U * D.size ≤ vol U

def Stack (U : Set (X (m+1))) (v b : ℝ) : Prop :=
  ∃ (A : Frame m) (D : Sides m b), Layout U v A D

/-- Proposition 8.1. Constants precede the domain, the frame and every side length. -/
def Bound : Prop :=
  ∀ (m : ℕ), 2 ≤ m → ∀ v : ℝ, 0 < v → ∃ c K : ℝ, 0 < c ∧ 0 < K ∧
    ∀ (U : Set (X (m+1))) (b k : ℝ), Stack U v b → 0 < k → K ≤ k*b →
      c * vol U * k^(m+1) / (k*b) ≤ L (m+1) * vol U * k^(m+1) - N U (k^2)

lemma Stack.pos (h : Stack U v b) : 0 < b := by
  obtain ⟨_,D,_⟩ := h
  exact D.pos

lemma Fits.vol_le (h : Fits D S) : vol S ≤ D.size := by
  obtain ⟨t, ht⟩ := h
  let u : Fin m → ℝ := fun i => t i + D.side i
  have hu : t ≤ u := fun i => le_add_of_nonneg_right (D.pos.trans_le (D.le i)).le
  have hm := (PiLp.volume_preserving_ofLp (Fin m)).measure_preimage
    (measurableSet_Icc (a := t) (b := u)).nullMeasurableSet
  have hs : S ⊆ WithLp.ofLp ⁻¹' Icc t u :=
    fun y hy => ⟨fun i => (ht y hy i).1, fun i => (ht y hy i).2⟩
  unfold vol
  apply (ENNReal.toReal_mono (by rw [hm]; exact isCompact_Icc.measure_lt_top.ne)
    (measure_mono hs)).trans_eq
  rw [hm, Real.volume_Icc_pi_toReal hu]
  simp [u, Sides.size]

lemma coord_mp (A : Frame m) :
    MeasurePreserving (coord A) (volume.prod volume) volume :=
  A.measurePreserving.comp (WithLp.volume_preserving_toLp ℝ (X m))

lemma slice_open (ho : IsOpen U) (A : Frame m) (x : ℝ) : IsOpen (slice A U x) :=
  ho.preimage ((coord A).continuous.comp (continuous_const.prodMk continuous_id))

lemma coord_bd (hb : IsBounded U) (A : Frame m) : IsBounded (coord A ⁻¹' U) := by
  rw [← ContinuousLinearEquiv.image_symm_eq_preimage]
  exact (coord A).symm.toContinuousLinearMap.lipschitzWith.isBounded_image hb

lemma slice_bd (hb : IsBounded U) (A : Frame m) (x : ℝ) : IsBounded (slice A U x) :=
  ((ContinuousLinearMap.snd ℝ ℝ (X m)).lipschitzWith.isBounded_image (coord_bd hb A)).subset
    (fun y hy => ⟨(x,y),hy,rfl⟩)

lemma heights_eq (A : Frame m) (U : Set (X (m+1))) :
    heights A U = Prod.fst '' (coord A ⁻¹' U) := by
  ext x
  exact ⟨fun ⟨y,hy⟩ => ⟨(x,y),hy,rfl⟩, fun ⟨z,hz,hx⟩ => hx ▸ ⟨z.2,hz⟩⟩

lemma heights_open (ho : IsOpen U) (A : Frame m) : IsOpen (heights A U) := by
  rw [heights_eq]
  exact isOpenMap_fst _ (ho.preimage (coord A).continuous)

lemma heights_bd (hb : IsBounded U) (A : Frame m) : IsBounded (heights A U) := by
  rw [heights_eq]
  exact (ContinuousLinearMap.fst ℝ ℝ (X m)).lipschitzWith.isBounded_image (coord_bd hb A)

lemma slice_integral {V : Set (X (m+1))} (hm : MeasurableSet V) (hb : IsBounded V)
    (A : Frame m) :
    Integrable (fun x => vol (slice A V x)) ∧ (∫ x, vol (slice A V x)) = vol V := by
  have hs := hm.preimage (coord A).continuous.measurable
  have he := (coord_mp A).measure_preimage hm.nullMeasurableSet
  have hf : (volume.prod volume) (coord A ⁻¹' V) ≠ ∞ := he.trans_ne hb.measure_lt_top.ne
  refine ⟨Measure.integrable_measure_prodMk_left hs hf, ?_⟩
  unfold vol
  rw [← he, Measure.prod_apply hs,
    ← integral_toReal (measurable_measure_prodMk_left hs).aemeasurable
      (Measure.ae_measure_lt_top hs hf)]
  rfl

lemma Layout.upper (h : Layout U v A D) : vol U ≤ axial A U * D.size := by
  obtain ⟨hi,he⟩ := slice_integral h.op.measurableSet h.bd A
  have hm := (heights_open h.op A).measurableSet
  have hf := (heights_bd h.bd A).measure_lt_top (μ := volume)
  rw [← he, axial, ← smul_eq_mul, ← setIntegral_const, ← integral_indicator hm]
  apply integral_mono_ae hi ((integrable_indicator_iff hm).mpr (integrableOn_const (C := D.size) hf.ne))
  filter_upwards [h.sections] with x hx
  by_cases ht : x ∈ heights A U
  · rw [indicator_of_mem ht]
    exact hx.2.vol_le
  · rw [indicator_of_notMem ht, Set.not_nonempty_iff_eq_empty.mp ht]
    simp [vol]

def Sides.scale (D : Sides m b) (hk : 0 < k) : Sides m (k*b) where
  side i := k * D.side i
  pos := mul_pos hk D.pos
  sorted := fun _ _ h => mul_le_mul_of_nonneg_left (D.sorted h) hk.le
  least := by
    obtain ⟨i,hi⟩ := D.least.1
    exact ⟨⟨i,by simp [hi]⟩, by rintro _ ⟨j,rfl⟩; exact mul_le_mul_of_nonneg_left (D.le j) hk.le⟩

lemma Sides.size_scale (D : Sides m b) (hk : 0 < k) :
    (D.scale hk).size = k^m * D.size := by simp [size, scale, Finset.prod_mul_distrib]

lemma vol_scale {d : ℕ} (U : Set (X d)) (hk : 0 < k) :
    vol (dilate k U) = k^d * vol U := by
  change (volume (k • U)).toReal = _
  rw [Measure.addHaar_smul_of_nonneg volume hk.le, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), finrank_euclideanSpace_fin]
  rfl

lemma slice_scale (A : Frame m) (U : Set (X (m+1))) (hk : 0 < k) (x : ℝ) :
    slice A (dilate k U) x = k • slice A U (k⁻¹*x) := by
  ext y
  constructor
  · rintro ⟨z,hz,he⟩
    refine ⟨k⁻¹ • y, ?_, smul_inv_smul₀ hk.ne' y⟩
    change coord A (k⁻¹ • (x,y)) ∈ U
    rw [map_smul, ← he, inv_smul_smul₀ hk.ne']
    exact hz
  · rintro ⟨z,hz,rfl⟩
    refine ⟨coord A (k⁻¹*x,z), hz, ?_⟩
    dsimp only
    rw [← map_smul]
    simp [Prod.smul_mk, hk.ne']

lemma axial_scale (A : Frame m) (U : Set (X (m+1))) (hk : 0 < k) :
    axial A (dilate k U) = k * axial A U := by
  have he : heights A (dilate k U) = k • heights A U := by
    ext x
    change (slice A (dilate k U) x).Nonempty ↔ _
    rw [slice_scale A U hk]
    constructor
    · rintro ⟨_,y,hy,rfl⟩
      exact ⟨_,⟨y,hy⟩,mul_inv_cancel_left₀ hk.ne' x⟩
    · rintro ⟨x,⟨y,hy⟩,rfl⟩
      dsimp only
      rw [smul_eq_mul, inv_mul_cancel_left₀ hk.ne']
      exact ⟨_,y,hy,rfl⟩
  unfold axial Measure.real
  rw [he, Measure.addHaar_smul_of_nonneg volume hk.le, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), Module.finrank_self, pow_one]

lemma Layout.scale (h : Layout U v A D) (hk : 0 < k) :
    Layout (dilate k U) v A (D.scale hk) := by
  refine ⟨h.op.smul₀ hk.ne', h.bd.smul₀ k, h.ne.image _, ?_, ?_⟩
  · filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure ℝ)
      (inv_ne_zero hk.ne')).ae h.sections] with x hx
    rw [slice_scale A U hk]
    refine ⟨hx.1.smul k, ?_⟩
    obtain ⟨t,ht⟩ := hx.2
    refine ⟨fun i => k * t i, ?_⟩
    rintro _ ⟨y,hy,rfl⟩ i
    change k * y i ∈ Icc (k*t i) (k*t i + k*D.side i)
    rw [← mul_add]
    exact ⟨mul_le_mul_of_nonneg_left (ht y hy i).1 hk.le,
      mul_le_mul_of_nonneg_left (ht y hy i).2 hk.le⟩
  · rw [vol_scale U hk, axial_scale A U hk, Sides.size_scale]
    convert mul_le_mul_of_nonneg_left h.fills (pow_pos hk (m+1)).le using 1
    ring

end Packing.Boxes
