-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Choose one sample per fine interval using only the measurable upper bound.
module
public import Packing.Core
public import Packing.Boxes.Phase

@[expose] public noncomputable section
open MeasureTheory Set Bornology Filter
open scoped Pointwise ENNReal Topology
namespace Packing.Boxes
variable {m : ℕ} {U : Set (X (m+1))} {v b k : ℝ}

variable {δ w ε l : ℝ} {A : Frame m} {q : ℕ}
  {speed : Set (X m) → Finset (X m) → ℝ}

/-- Find a point below the mean of a majorant. The underlying speed function f
need not be measurable. -/
lemma below_mean {p : ℝ → Prop} {a b : ℝ} (hab : a < b) {f g : ℝ → ℝ} (hg : IntegrableOn g (Ioc a b))
    (hle : ∀ᵐ x ∂volume.restrict (Ioc a b), p x ∧ f x ≤ g x) :
    ∃ x, (x ∈ Ioc a b ∧ p x) ∧ (b-a)*f x ≤ ∫ y in Ioc a b, g y := by
  have hm := Real.volume_real_Ioc_of_le hab.le
  have hn : volume.restrict (Ioc a b) ≠ 0 := by
    intro hh
    have h0 := measureReal_restrict_apply_univ (μ := volume) (Ioc a b)
    rw [hh,hm] at h0
    simp at h0
    linarith
  have he := (ae_restrict_mem measurableSet_Ioc).and hle
  obtain ⟨x,hx,hx'⟩ := exists_notMem_null_le_average hn hg (ae_iff.mp he)
  have hpx : x ∈ Ioc a b ∧ p x ∧ f x ≤ g x := not_not.mp hx
  rw [setAverage_eq,hm,smul_eq_mul,le_inv_mul_iff₀ (sub_pos.mpr hab)] at hx'
  exact ⟨x,⟨hpx.1,hpx.2.1⟩, (mul_le_mul_of_nonneg_left hpx.2.2 (sub_pos.mpr hab).le).trans hx'⟩

/-- A uniform mesh of N pieces inside one coarse cell. -/
lemma sample_cell {p : ℝ → Prop} {a b d : ℝ} {N : ℕ} (hd : 0 < d) (hN : a + N*d = b)
    {f g : ℝ → ℝ} (hg : IntegrableOn g (Ioc a b))
    (hle : ∀ᵐ x ∂volume.restrict (Ioc a b), p x ∧ f x ≤ g x) :
    ∃ y : ℕ → ℝ, (∀ j < N, y j ∈ Ioc (a+j*d) (a+↑(j+1:ℕ)*d) ∧ p (y j)) ∧
      (∑ j ∈ Finset.range N, d*f (y j)) ≤ ∫ x in Ioc a b, g x := by
  let t := fun j : ℕ => a+j*d
  have ht : StrictMono t := by
    intro i j hij
    unfold t
    gcongr
  have h0 : t 0 = a := by simp [t]
  have htN : t N = b := hN
  have hsub (j) (hj : j < N) : Ioc (t j) (t (j+1)) ⊆ Ioc a b :=
    Ioc_subset_Ioc (h0 ▸ ht.monotone (Nat.zero_le j)) (htN ▸ ht.monotone hj)
  have hlt (j : ℕ) := ht (Nat.lt_succ_self j)
  have hrep (j) (hj : j < N) := below_mean (hlt j) (hg.mono_set (hsub j hj))
    (ae_restrict_of_ae_restrict_of_subset (hsub j hj) hle)
  choose! y hy hy' using hrep
  refine ⟨y,hy,?_⟩
  have hh := intervalIntegral.sum_integral_adjacent_intervals (a := t) (n := N)
    (fun j hj => (intervalIntegrable_iff_integrableOn_Ioc_of_le (hlt j).le).mpr
      (hg.mono_set (hsub j hj)))
  have he (j) := intervalIntegral.integral_of_le (f := g) (μ := volume) (hlt j).le
  simp_rw [he] at hh
  rw [h0,htN,intervalIntegral.integral_of_le (h0 ▸ htN ▸ ht.monotone (Nat.zero_le N) : a ≤ b)] at hh
  rw [← hh]
  refine Finset.sum_le_sum fun j hj => ?_
  have hyj := hy' j (Finset.mem_range.mp hj)
  rw [show t (j+1)-t j=d by simp [t,add_mul]] at hyj
  exact hyj

/-- Integrate the finite comparison on a block of equal cells that covers the
projection. Only the same packet list is used throughout each coarse cell. -/
lemma PhaseComparison.integrated (hp : PhaseComparison w ε speed)
    (ho : IsOpen U) (hb : IsBounded U) (hne : U.Nonempty) (hconv : ∀ᵐ x, Convex ℝ (slice A U x)) (hq : Strict U q)
    {g : ℝ → ℝ} (hg : Integrable g) (hoff : ∀ x, x ∉ heights A U → g x = 0)
    {a : ℕ → ℝ} {n : ℕ} (hl : 0 < l) (ha : ∀ i, a (i+1) = a i + l)
    (hproj : heights A U ⊆ Ioc (a 0) (a n))
    (P : ℕ → Finset (X m)) (h : ℕ → ℝ → ℝ)
    (hP : ∀ i, Spaced w (P i)) (hi : ∀ i, IntegrableOn (h i) (Ioc (a i) (a (i+1))))
    (hs : ∀ i, ∀ᵐ x ∂volume.restrict (Ioc (a i) (a (i+1))),
        speed (slice A U x) (P i) ≤ g x + h i x) :
    Real.pi * q ≤ (∫ x, g x) + ∑ i ∈ Finset.range n,
      ((∫ x in Ioc (a i) (a (i+1)), h i x) + 2*ε*(P i).card) := by
  obtain ⟨δ,hδ,hh⟩ := hp U ho hb hne A q hq
  obtain ⟨N,hN⟩ := exists_nat_gt (l/δ)
  have hn : 0 < (N:ℝ) := (div_pos hl hδ).trans hN
  let d := l/N
  have hd : 0 < d := div_pos hl hn
  have hδ' : d < δ := (div_lt_iff₀ hn).mpr (by
    rw [mul_comm]; exact (div_lt_iff₀ hδ).mp hN)
  have hlen (i) : a i + N*d = a (i+1) := by rw [ha]; unfold d; rw [mul_div_cancel₀ _ hn.ne']
  have hrep (i) := sample_cell hd (hlen i)
    (show IntegrableOn (fun x => g x + h i x) _ from hg.integrableOn.add (hi i))
    ((ae_restrict_of_ae hconv).and (hs i))
  choose y hy hy' using hrep
  apply (hh a n N d hd hδ' hlen hproj P hP y hy).trans
  have hstep (i) : a i < a (i+1) := by rw [ha]; linarith
  have ham := strictMono_nat_of_lt_succ hstep
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (a := a) (n := n)
    (fun _ _ => hg.intervalIntegrable)
  have he (i) := intervalIntegral.integral_of_le (f := g) (μ := volume) (hstep i).le
  simp_rw [he] at hsum
  rw [intervalIntegral.integral_of_le (ham.monotone (Nat.zero_le n)),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx =>
      hoff x (fun hu => hx (hproj hu)))] at hsum
  rw [← hsum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have ht := hy' i
  rw [integral_add hg.integrableOn (hi i)] at ht
  rw [← add_assoc]
  exact add_le_add ht le_rfl

end Packing.Boxes
