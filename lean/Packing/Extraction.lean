-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Spectral projections and disjoint extraction in Section 7.
module
public import Packing.Core
public import Packing.Estimates
public import Packing.Extraction.Gaussian
public import Packing.Extraction.Sharp
public import Packing.Extraction.Truncation

@[expose] public noncomputable section
open Bornology Filter MeasureTheory Set HeatDomain TauCeti TauCeti.Manifold
open PaperLib.RiemannianGeometry
open scoped InnerProductSpace RealInnerProductSpace Topology ENNReal Function
namespace Packing.Extraction
variable {d m : ℕ} {U V : Set (X d)} {s t k : ℝ}

open Metric

theorem root_linear (hd : 1 ≤ d) {a x : ℝ} (ha : 0 < a) (hx : 0 ≤ x) :
    a * x ^ (1/(d : ℝ)) ≤ a ^ (1/(d:ℝ)) * (a+x) := by
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0:ℝ) < d := by linarith
  rcases le_total x a with h|h
  · calc
      _ ≤ a * a ^ (1/(d : ℝ)) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx h (by positivity)) ha.le
      _ ≤ _ := by rw [mul_comm]; gcongr; linarith
  · have hh := Real.rpow_le_self_of_one_le ((one_le_div ha).mpr h)
      (show 1/(d:ℝ) ≤ 1 by rw [div_le_iff₀ hd0]; linarith)
    rw [Real.div_rpow hx ha.le,div_le_div_iff₀ (by positivity) ha] at hh
    linarith [mul_nonneg ha.le (Real.rpow_nonneg ha.le (1/(d:ℝ)))]

theorem factor_cost (hd : 1 ≤ d) (hk : 0 < k) (hb : IsBounded U)
    {D : Set (X d)} (hD : IsBounded D) {a : ℝ} (ha : 0 < a) :
    a * (∫ x in U, factor k D x) ≤
      a ^ (1/(d:ℝ)) * (a * Packing.vol U + kernelCost d * Packing.vol D) := by
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have hi : IntegrableOn (factor k D) U :=
    ((factor_cont hk hD).continuousOn.integrableOn_compact hb.isCompact_closure).mono_set subset_closure
  have he : IntegrableOn (envelope k D) U :=
    ((env_cont hk hD).continuousOn.integrableOn_compact hb.isCompact_closure).mono_set subset_closure
  rw [← integral_const_mul]
  refine (integral_mono (hi.const_mul _)
    (((integrable_const a).add he).const_mul (a ^ (1/(d:ℝ))))
    (fun x => root_linear hd ha (envelope_nn hk D x))).trans ?_
  simp only [Pi.add_apply]
  rw [integral_const_mul,integral_add (integrable_const a) he, setIntegral_const,
    smul_eq_mul,mul_comm (volume.real U)]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (env_total hk hb hD)) (by positivity)

theorem total_cost (hd : 1 ≤ d) (hk : 0 < k)
    (P D : Fin m → Set (X d)) (hb : ∀ i, IsBounded (P i)) (hD : ∀ i, IsBounded (D i))
    (hV : 0 < totVol P) :
    (∑ i, ∫ x in P i, factor k (D i) x) ≤
      (totVol D / totVol P) ^ (1/(d:ℝ)) * ((1 + kernelCost d) * totVol P) := by
  let α := totVol D / totVol P
  have ha0 : 0 ≤ α := div_nonneg (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg) hV.le
  have hc : Continuous (fun a : ℝ => a ^ (1/(d:ℝ)) * ((1 + kernelCost d) * totVol P)) :=
    (continuous_id.rpow_const (fun _ => Or.inr (by positivity))).mul continuous_const
  apply ge_of_tendsto (hc.continuousWithinAt (x := α) (s := Ioi α)).tendsto
  filter_upwards [self_mem_nhdsWithin] with a (ha : α < a)
  have ha' := ha0.trans_lt ha
  have hDa : totVol D ≤ a * totVol P := (div_le_iff₀ hV).mp ha.le
  apply le_of_mul_le_mul_left _ ha'
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum (fun i _ => factor_cost hd hk (hb i) (hD i) ha')).trans ?_
  rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
  change a ^ (1/(d:ℝ)) * (a * totVol P + kernelCost d * totVol D) ≤ _
  linarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hDa (kernelCost_nonneg d))
    (Real.rpow_nonneg ha'.le (1/(d:ℝ)))]

def window (K k : ℝ) (D : Set (X d)) (x : X d) :=
  Real.sqrt (K * peak d (k⁻¹^2)) * factor k D x

theorem inv_time (hk : 0 < k) : k⁻¹^2 * k^2 = 1 := by field_simp

theorem window_weight (hd : 1 ≤ d) (hk : 0 < k) {D : Set (X d)} (hb : IsBounded D) (K : ℝ) :
    Weight k (window K k D) := factor_weight hd hk hb (Real.sqrt_nonneg _)

/-- A single ball of shared volume forces a cutoff on both sides. -/
theorem window_lower {K : ℝ} (hK : 0 < K) (hd : 1 ≤ d) (hk : 0 < k)
    {D T : Set (X d)} (hb : IsBounded D) (x : X d) (hT : MeasurableSet T)
    (hsub : T ⊆ D) (hx : T ⊆ ball x k⁻¹) :
    K * peak d (k⁻¹^2) * (scale d (Packing.vol T) / k⁻¹^2) ≤ window K k D x ^ 2 := by
  have hp := peak_pos d (sq_pos_of_pos (inv_pos.mpr hk))
  have hv : 0 ≤ Packing.vol T := ENNReal.toReal_nonneg
  have hd0 : (0:ℝ) < d := by exact_mod_cast hd
  rw [window,mul_pow,Real.sq_sqrt (by positivity)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hh := Real.rpow_le_rpow (mul_nonneg (pow_nonneg hk.le d) hv)
    (factor_lower hk hb x hT hsub hx) (by positivity : 0 ≤ 1/(d:ℝ))
  refine le_trans (le_of_eq ?_) (pow_le_pow_left₀ (by positivity) hh 2)
  rw [Real.mul_rpow (by positivity) hv,← Real.rpow_natCast_mul hk.le,
    mul_one_div_cancel hd0.ne', Real.rpow_one,mul_pow, ← Real.rpow_mul_natCast hv]
  rw [scale,inv_pow,div_inv_eq_mul]
  push_cast
  rw [show 1/(d : ℝ)*2=2/d by ring,mul_comm]

theorem no_intersection {K : ℝ} (hK : 0 < K) (hproj : Projection d K)
    (hk : 0 < k) {A B : Set (X d)} {h : RegularData A} {j : RegularData B}
    (M : Modes h) (Q : Modes j) {D D' : Set (X d)} (hb : IsBounded D) (hb' : IsBounded D')
    (b : X d) (h1 : A ∩ shift B b ⊆ D) (h2 : B ∩ shift A (-b) ⊆ D') (p : X d)
    (hp : p ∈ cut M (band h (k^2)) (window K k D)) :
    p-b ∉ cut Q (band j (k^2)) (window K k D') := by
  rintro ⟨hq,hq'⟩
  let T := A ∩ shift B b ∩ ball p k⁻¹
  have ht : IsOpen T := (h.isOpen.inter (shift_open j.isOpen b)).inter isOpen_ball
  have ht' : shift T (-b) ⊆ D' := by
    intro x hx
    change x - -b ∈ T at hx
    apply h2
    refine ⟨?_,hx.1.1⟩
    simpa only [sub_neg_eq_add, add_sub_cancel_right] using (show x - -b - b ∈ B from hx.1.2)
  have hball : shift T (-b) ⊆ ball (p-b) k⁻¹ := by
    intro x hx
    have he := mem_ball.mp (show x - -b ∈ ball p k⁻¹ from hx.2)
    rw [dist_eq_norm] at he
    rw [mem_ball,dist_eq_norm, show x - (p-b) = x - -b - p by abel]
    exact he
  have hleft := window_lower hK h.dim hk hb p ht.measurableSet
    (inter_subset_left.trans h1) inter_subset_right
  have hright := window_lower hK j.dim hk hb' (p-b)
    (shift_open ht (-b)).measurableSet ht' hball
  rw [shift_vol] at hright
  have hlow {Y : Set (X d)} (hy : RegularData Y) (i : ℕ) (hi : i ∈ band hy (k^2)) :
      k⁻¹^2 * eigenvalue Y i ≤ 1 :=
    (mul_le_mul_of_nonneg_left (mem_band.mp hi) (sq_nonneg _)).trans (inv_time hk).le
  have hbound := hproj M Q _ (inv_pos.mpr hk) _ _ (hlow h) (hlow j) p b hp.1 hq
  have hnn := (window_weight h.dim hk hb K).nn p
  have hnn' := (window_weight j.dim hk hb' K).nn (p-b)
  have hlt := (mul_le_mul_of_nonneg_right hp.2.le hnn').trans_lt
    (mul_lt_mul_of_pos_left hq' (hnn.trans_lt hp.2))
  rcases le_total (window K k D p) (window K k D' (p-b)) with hi|hi
  · exact hlt.not_ge (hbound.trans (hleft.trans
      (by rw [sq]; exact mul_le_mul_of_nonneg_left hi hnn)))
  · exact hlt.not_ge (hbound.trans (hright.trans
      (by rw [sq]; exact mul_le_mul_of_nonneg_right hi hnn')))


def IsCut (K k : ℝ) (U D F : Set (X d)) : Prop :=
  ∀ h : RegularData U, ∃ M : Modes h, F = cut M (band h (k^2)) (window K k D)

theorem disjoint_cuts {K : ℝ} (hK : 0 < K) (hproj : Projection d K)
    (hd : 1 ≤ d) (hk : 0 < k) (P : Fin m → Set (X d)) (Λ : AddSubgroup (X d))
    (ho : ∀ i, IsOpen (P i)) (hb : ∀ i, IsBounded (P i))
    (F : Fin m → Set (X d)) (hsub : ∀ i, F i ⊆ P i)
    (hc : ∀ i, IsCut K k (P i) (affected P Λ i) (F i)) :
    Pairwise (Disjoint on fun p : Fin m × Λ => shift (F p.1) p.2) := by
  rintro ⟨i,g⟩ ⟨j,r⟩ hne
  apply Set.disjoint_left.mpr
  intro x hi hj
  change x - g.val ∈ F i at hi
  change x - r.val ∈ F j at hj
  let b := r.val - g.val
  have hneq : j ≠ i ∨ b ≠ 0 := by
    by_contra! he
    exact hne (Prod.ext he.1.symm (Subtype.ext (sub_eq_zero.mp he.2).symm))
  have h1 : P i ∩ shift (P j) b ⊆ affected P Λ i := by
    intro y hy
    exact ⟨hy.1,j,b,Λ.sub_mem r.property g.property,hneq,hy.2⟩
  have h2 : P j ∩ shift (P i) (-b) ⊆ affected P Λ j := by
    intro y hy
    exact ⟨hy.1,i,-b,Λ.neg_mem (Λ.sub_mem r.property g.property),
      hneq.imp Ne.symm neg_ne_zero.mpr,hy.2⟩
  obtain ⟨M,hM⟩ := hc i ⟨hd,ho i,hb i,⟨_,hsub i hi⟩⟩
  obtain ⟨Q,hQ⟩ := hc j ⟨hd,ho j,hb j,⟨_,hsub j hj⟩⟩
  rw [hM] at hi
  rw [hQ] at hj
  apply no_intersection hK hproj hk M Q ((hb i).subset (show affected P Λ i ⊆ P i from fun _ h => h.1))
    ((hb j).subset (show affected P Λ j ⊆ P j from fun _ h => h.1)) b h1 h2 _ hi
  rwa [show x - g.val - b = x - r.val by unfold b; abel]

theorem peak_freq (hk : 0 < k) : peak d (k⁻¹ ^ 2) = peak d 1 * k ^ d := by
  rw [peak,peak,mul_one, Real.mul_rpow (by positivity) (by positivity)]
  congr 1
  rw [← Real.rpow_natCast_mul (by positivity), Real.inv_rpow hk.le]
  push_cast
  rw [show 2 * (-(d:ℝ)/2) = -(d:ℝ) by ring, Real.rpow_neg hk.le, inv_inv,Real.rpow_natCast]

def charge (d : ℕ) (K : ℝ) := 2 * Real.exp 1 * (2*d) * Real.sqrt K * peak d 1

theorem charge_pos {K : ℝ} (hd : 1 ≤ d) (hK : 0 < K) : 0 < charge d K := by
  have hd0 : (0:ℝ) < d := by exact_mod_cast hd
  unfold charge
  have := peak_pos d one_pos
  positivity

theorem exists_cut {g : ℝ → ℝ} (hf : FaberKrahn d g) {K : ℝ} (hK : 0 < K)
    (hd : 1 ≤ d) (hk : 0 < k) (ho : IsOpen U) (hb : IsBounded U)
    {D : Set (X d)} (hD : IsBounded D) :
    ∃ F, IsOpen F ∧ F ⊆ U ∧ IsCut K k U D F ∧ ∀ ζ : ℝ, 0 < ζ → ζ < 1/2 →
      ζ * (N U (k^2) - N F ((1+ζ)^2*k^2)) ≤
      charge d K * k^d * (∫ x in U, factor k D x) := by
  rcases eq_empty_or_nonempty U with hem|hne
  · subst U
    refine ⟨∅,isOpen_empty,Subset.rfl,fun h => (h.nonempty.ne_empty rfl).elim,?_⟩
    simp [N, HeatDomain.count]
  let h : RegularData U := ⟨hd,ho,hb,hne⟩
  obtain ⟨M⟩ := modes_exist h
  have hw := window_weight hd hk hD K
  have ht := sq_pos_of_pos (inv_pos.mpr hk)
  refine ⟨cut M (band h (k^2)) (window K k D),cut_open M _ hw.cont,fun _ hx => hx.1,
    fun _ => ⟨M,rfl⟩, fun ζ hζ hζ' => ?_⟩
  refine (cut_count hf M hk (inv_time hk) ht hw hζ hζ').trans (le_of_eq ?_)
  unfold window charge
  rw [integral_const_mul,Real.sqrt_mul hK.le]
  have he := Real.sq_sqrt (peak_pos d ht).le
  rw [peak_freq hk] at *
  linear_combination
    (2 * Real.exp 1 * (2*d) * Real.sqrt K * (∫ x in U, factor k D x)) * he


/-- Theorem 7.1. The projection estimate and the scalar Gaussian inequality
suffice for the full extraction. The comparison uses the form
‖v‖² + k⁻² ‖∇v‖² and one cutoff at each location, independent of ζ. -/
theorem extraction_of_projection (hd : 2 ≤ d) {g : ℝ → ℝ} (hf : FaberKrahn d g)
    {K : ℝ} (hK : 0 < K) (hproj : Projection d K) : Bound d := by
  have hd' : 1 ≤ d := by omega
  have hC := charge_pos hd' hK
  have hcost := kernelCost_nonneg d
  refine ⟨charge d K * (1+kernelCost d), by positivity, ?_⟩
  intro m P Λ _ ho hb hV k hk
  let D := affected P Λ
  have hD (i) : IsBounded (D i) := (hb i).subset fun _ hx => hx.1
  choose F hF hsub hc hn using fun i => exists_cut hf hK hd' hk (ho i) (hb i) (hD i)
  refine ⟨F,hF,hsub,disjoint_cuts hK hproj hd' hk P Λ ho hb F hsub hc,?_⟩
  intro ζ hζ hζ'
  have hi := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hn i ζ hζ hζ')
  rw [← Finset.mul_sum,Finset.sum_sub_distrib,← Finset.mul_sum] at hi
  have he := hi.trans (mul_le_mul_of_nonneg_left (total_cost hd' hk P D hb hD hV)
    (by positivity))
  rw [sub_le_comm]
  apply le_of_mul_le_mul_left _ hζ
  refine he.trans (le_of_eq ?_)
  rw [show totVol D / totVol P = overlap P Λ from rfl]
  field_simp

/-- Theorem 7.1 with the standard Gaussian hypotheses. Discreteness is
part of the shared statement. The proof works for any additive subgroup. -/
theorem theorem_7_1 (hd : 2 ≤ d) {g : ℝ → ℝ} (hf : StandardFK d g)
    (hp : Profile g) (hc : Complementary g) : Bound d := by
  obtain ⟨K,hK,hproj⟩ := projection hd hf.scaled hp hc
  exact extraction_of_projection hd hf.scaled hK hproj
/-- Lemma 7.2 in terms of the same three inputs as the extraction theorem. -/
theorem lemma_7_2_standard (hd : 2 ≤ d) {g : ℝ → ℝ} (hf : StandardFK d g)
    (hp : Profile g) (hc : Complementary g) :
    ∃ K : ℝ, 0 < K ∧ ∀ {U V : Set (X d)} {h : RegularData U} {j : RegularData V}
      (M : Modes h) (B : Modes j) (p : X d),
      density M p * density B p ≤ K * Packing.vol (U ∩ V ∩ ball p 1) ^ (2/(d:ℝ)) :=
  lemma_7_2 hd hf.scaled hp hc

end Packing.Extraction
