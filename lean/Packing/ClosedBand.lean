-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Packing.Extraction

@[expose] public noncomputable section
open MeasureTheory Set HeatDomain Metric
namespace Packing.Extraction

variable {d : ℕ} {U : Set (X d)}

/-- Pointwise norm of the spectral projection through one, extended by zero.
On an empty open set the list has no elements and the norm vanishes. -/
def BandNorm (U : Set (X d)) (r : X d → ℝ) : Prop :=
  (U = ∅ ∧ r = 0) ∨ ∃ (h : RegularData U) (M : Modes h), r = density M

theorem bandNorm_exists (hd : 1 ≤ d) (ho : IsOpen U) (hb : Bornology.IsBounded U) :
    ∃ r, BandNorm U r := by
  rcases U.eq_empty_or_nonempty with he|hn
  · exact ⟨0, Or.inl ⟨he,rfl⟩⟩
  let h : RegularData U := ⟨hd,ho,hb,hn⟩
  obtain ⟨M⟩ := modes_exist h
  exact ⟨_,Or.inr ⟨h,M,rfl⟩⟩

/-- Lemma 7.2, including empty sets and points outside either open set. -/
theorem projection_bound (hd : 2 ≤ d) {g : ℝ → ℝ} (hf : StandardFK d g)
    (hp : Profile g) (hc : Complementary g) :
    ∃ K : ℝ, 0 < K ∧ ∀ {U V : Set (X d)} {u v : X d → ℝ},
      BandNorm U u → BandNorm V v → ∀ p : X d,
      u p * v p ≤ K * Packing.vol (U ∩ V ∩ ball p 1) ^ (2/(d:ℝ)) := by
  obtain ⟨K,hK,h⟩ := lemma_7_2_standard hd hf hp hc
  refine ⟨K,hK,?_⟩
  intro U V u v hu hv p
  have h0 : 0 ≤ Packing.vol (U ∩ V ∩ ball p 1) := ENNReal.toReal_nonneg
  rcases hu with ⟨_,rfl⟩|⟨_,M,rfl⟩
  · rw [Pi.zero_apply,zero_mul]
    positivity
  rcases hv with ⟨_,rfl⟩|⟨_,B,rfl⟩
  · rw [Pi.zero_apply,mul_zero]
    positivity
  exact h M B p

end Packing.Extraction
