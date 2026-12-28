-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - The Fourier shell estimates for nested domains in Section 2.
module
public import Packing.Shell.Graph
import TauCeti.MeasureTheory.Function.Lp.Norm

@[expose] public noncomputable section
open MeasureTheory Set Module
open scoped InnerProductSpace
namespace Packing.Shell
variable {d : ℕ} {t : ℝ}

open Filter HeatDomain
open scoped ENNReal Topology ComplexConjugate

variable {S F : Set (X d)}

theorem counted {E : ℝ} (hd : 2 ≤ d) (hf : IsOpen F) (hb : Bornology.IsBounded F)
    (i : Fin (count F E)) : eigenvalue F i ≤ E := by
  classical
  rcases F.eq_empty_or_nonempty with he|hn
  · have h0 : count F E = 0 := by simp [count,he]
    exact False.elim (Nat.not_lt_zero _ (i.isLt.trans_eq h0))
  have hv : volume F ≠ ⊤ := hb.measure_lt_top.ne
  have hx := ((eigenvalue_atTop (by omega) hf hn hv).eventually_gt_atTop E).exists
  let k := Nat.find hx
  have he : {i | eigenvalue F i ≤ E} = Iio k := by
    ext j
    change eigenvalue F j ≤ E ↔ j < k
    exact ⟨fun h => lt_of_not_ge fun hi => (not_lt.mpr h)
      ((show E < eigenvalue F k from Nat.find_spec hx).trans_le
        (eigenvalue_monotone (by omega) hf hn hi)),
      fun h => le_of_not_gt (Nat.find_min hx h)⟩
  have hc : count F E = k := by simp [count, hn.ne_empty, he]
  exact (Set.ext_iff.mp he i).mpr (i.isLt.trans_eq hc)

variable {n : ℕ}

def combine (f : Fin n → Hspace S) (h : Orthonormal ℂ f) : Trial n →ₗᵢ[ℂ] Hspace S where
  toFun u := ∑ i, u i • f i
  map_add' u v := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c u := by simp [smul_smul,Finset.smul_sum]
  norm_map' u := by
    change ‖∑ i, u i • f i‖ = ‖u‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      @InnerProductSpace.norm_sq_eq_re_inner ℂ (Hspace S), h.inner_sum,
      PiLp.norm_sq_eq_of_L2]
    simp [Complex.sq_norm, Complex.normSq_apply]

theorem sum_energy {g : Fin n → Fields S} {e : Fin n → ℝ}
    (hg : ∀ i j, ⟪g i,g j⟫_ℂ = if i = j then (e i : ℂ) else 0)
    (u : Trial n) :
    ‖∑ i, u i • g i‖^2 = ∑ i, ‖u i‖^2 * e i := by
  rw [@InnerProductSpace.norm_sq_eq_re_inner ℂ (Fields S)]
  simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, hg,
    mul_ite, mul_zero]
  simp [← mul_assoc, Complex.sq_norm,Complex.normSq_apply]

theorem graph_energy (hs : IsOpen S) (hb : Bornology.IsBounded S) (hfs : F ⊆ S)
    {u : Hspace S} {g : Fields S} (hz : (u,g) ∈ graph F S) :
    ∃ G, WeakGradient (S.indicator (⇑u)) G ∧ (∫ x, ‖G x‖^2) = ‖g‖^2 := by
  refine ⟨_,graph_grad hs hb hfs hz,?_⟩
  have hh : MemLp (S.indicator (⇑g)) 2 :=
    (memLp_indicator_iff_restrict hs.measurableSet.nullMeasurableSet).mpr (Lp.memLp g)
  rw [integral_norm_sq_eq_toReal_eLpNorm_sq hh.aestronglyMeasurable,
    eLpNorm_indicator_eq_eLpNorm_restrict hs.measurableSet.nullMeasurableSet, Lp.norm_def]

/-- Realization of all counted modes including all ties, with no boundary regularity. -/
theorem domain_modes (hd : 2 ≤ d) (hf : IsOpen F) (hbf : Bornology.IsBounded F)
    (hs : IsOpen S) (hb : Bornology.IsBounded S) (hfs : F ⊆ S) (t : ℝ) :
    ∃ M : DomainModes F S t, ∀ v, ∃ g, (M.first v, g) ∈ graph F S := by
  obtain ⟨f,g,hf',hz,hg⟩ := mode_family hd hf hbf hfs 1
  obtain ⟨f',g',horth,hz',hg'⟩ := mode_family hd hs hb (Subset.rfl) (1-t)
  have hmem (v : Trial (count F 1)) : (combine f hf' v, ∑ i, v i • g i) ∈ graph F S := by
    change (∑ i, v i • f i, ∑ i, v i • g i) ∈ graph F S
    have he : (∑ i, v i • f i, ∑ i, v i • g i) = ∑ i, v i • (f i,g i) := by
      suffices ∀ s : Finset (Fin (count F 1)), (∑ i ∈ s, v i • f i, ∑ i ∈ s, v i • g i) =
          ∑ i ∈ s, v i • (f i,g i) from this _
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s h ih =>
        rw [Finset.sum_insert h, Finset.sum_insert h, Finset.sum_insert h, ← ih]
        rfl
    rw [he]
    exact Submodule.sum_mem _ (fun i _ => (graph F S).smul_mem (v i) (hz i))
  refine ⟨⟨combine f hf', f', horth, ?_,?_⟩, fun v => ⟨_,hmem v⟩⟩
  · intro v
    obtain ⟨G,hG,he⟩ := graph_energy hs hb hfs (hmem v)
    refine ⟨G,hG,he.trans_le ?_⟩
    rw [sum_energy hg, PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_le_sum fun i _ =>
      mul_le_of_le_one_right (sq_nonneg _) (counted hd hf hbf i)
  intro i
  obtain ⟨G,hG,he⟩ := graph_energy hs hb Subset.rfl (hz' i)
  refine ⟨G,hG,he.trans ?_⟩
  rw [@InnerProductSpace.norm_sq_eq_re_inner ℂ (Fields S), hg', ite_eq_left rfl]
  exact Complex.ofReal_re _

end Packing.Shell
