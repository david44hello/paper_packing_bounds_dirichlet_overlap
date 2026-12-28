-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Extend the divergence identities by compact approximation and remove the G component.
module
public import Packing.Core
public import Packing.Filler.Divergence

@[expose] public noncomputable section
open MeasureTheory Set
namespace Packing.Filler

open Filter
open scoped Topology

variable {d : ℕ} {R t M : ℝ} {K : Lattice d → ℂ} {E : Finset (Lattice d)}
  {p : Lattice d} {U : Set (X d)}

/-- Fourier identity needed only on compact tests. z is 1 inside U or
0 for tests supported in a disjoint open set. -/
def Acts (R : ℝ) (U : Set (X d)) (K : Lattice d → ℂ) (z : ℂ) : Prop :=
  ∀ a ∈ HeatDomain.testFunctions U, ∀ b ∈ HeatDomain.testFunctions U, ∀ p,
    HasSum (fun q => K (p - q) * coeff R a b q) (z * coeff R a b p)

def TestField {n : ℕ} {Z : Cell d} (P : Places Z R n) (K : Lattice d → ℂ) : Prop :=
  Acts R (P.set Z.U) K 1 ∧ ∀ O : Set (X d), IsOpen O → O ⊆ cube d R →
    Disjoint (P.set Z.U) O → Acts R O K 0

private theorem young {x y a δ : ℝ} (ha : 0 < a) :
    δ * (x * y) ≤ δ ^ 2 * (x ^ 2 * a⁻¹) + a * y ^ 2 := by
  field_simp
  nlinarith [sq_nonneg (δ*x - a*y), sq_nonneg (δ*x), sq_nonneg (a*y)]

private theorem convolution_error (hk : WeightedSum R t E K M) (hp : p ∈ E)
    (ht : 0 < t) {δ : ℝ} (hδ : 0 < δ) {f : Lattice d → ℂ}
    (h : ∀ s : Finset (Lattice d),
      ∑ q ∈ s, (1 + ‖frequency R q‖ ^ 2) * ‖f q‖ ^ 2 ≤ δ ^ 2)
    (s : Finset (Lattice d)) :
    ‖∑ q ∈ s, K (p - q) * f q‖ ≤ δ * (M + (1 + t⁻¹)) := by
  let w := fun q : Lattice d => 1 + |excess R q| / t
  have hJ (q) : (w q)⁻¹ ≤ angularSum R t E (p - q) := by
    have hle := Finset.single_le_sum (f := fun i => invWeight R t (i - (p - q)))
      (fun _ _ => by unfold invWeight; positivity) hp
    rw [sub_sub_cancel] at hle
    exact hle
  have hK : (∑ q ∈ s, ‖K (p - q)‖ ^ 2 * angularSum R t E (p - q)) ≤ M := by
    have he := hk (s.image (fun q => p - q))
    rwa [Finset.sum_image (by intro i _ j _ hij; exact sub_right_inj.mp hij)] at he
  have hpt (q : Lattice d) :
      δ * ‖K (p - q) * f q‖ ≤ δ ^ 2 * (‖K (p - q)‖ ^ 2 * angularSum R t E (p - q)) +
      (1 + t⁻¹) * ((1 + ‖frequency R q‖ ^ 2) * ‖f q‖ ^ 2) := by
    have hq : w q ≤ (1 + t⁻¹) * (1 + ‖frequency R q‖ ^ 2) := by
      unfold w excess
      have h1 : |‖frequency R q‖ ^ 2 - 1| ≤ 1 + ‖frequency R q‖ ^ 2 :=
        abs_le.mpr ⟨by nlinarith, by linarith⟩
      rw [div_eq_mul_inv]
      linarith [mul_le_mul_of_nonneg_right h1 (inv_pos.mpr ht).le, sq_nonneg ‖frequency R q‖]
    rw [norm_mul, ← mul_assoc (1 + t⁻¹)]
    refine (young (show 0 < w q by unfold w; positivity)).trans ?_
    exact add_le_add (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hJ q) (sq_nonneg _)) (sq_nonneg _))
      (mul_le_mul_of_nonneg_right hq (sq_nonneg _))
  refine (norm_sum_le _ _).trans ?_
  apply le_of_mul_le_mul_left _ hδ
  have hh := Finset.sum_le_sum (s := s) fun q _ => hpt q
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hh
  linarith only [hh, mul_le_mul_of_nonneg_left hK (sq_nonneg δ),
    mul_le_mul_of_nonneg_left (h s) (by positivity : 0 ≤ 1 + t⁻¹)]

theorem Acts.extend {z : ℂ} (ha : Acts R U K z) (hz : ‖z‖ ≤ 1)
    (hk : WeightedSum R t E K M) (hp : p ∈ E) (ht : 0 < t)
    {f : Coeff d} (hf : Dirichlet R U f) :
    HasSum (fun q => K (p - q) * f q) (z * f p) := by
  have hm : 0 ≤ M := by simpa using hk ∅
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := (ε / 2) / (M + (1 + t⁻¹) + 1)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨a, ha', b, hb', hh⟩ := hf _ (sq_pos_of_pos hδ)
  have h1 := hh {p}
  rw [Finset.sum_singleton] at h1
  have h2 : ‖f p - coeff R a b p‖ ≤ δ := by
    apply le_of_sq_le_sq _ hδ.le
    exact (le_mul_of_one_le_left (sq_nonneg _) (le_add_of_nonneg_right (sq_nonneg _))).trans h1
  have hx := ha a ha' b hb' p
  filter_upwards [Metric.tendsto_nhds.mp hx _ (half_pos hε)] with s hs
  have he := convolution_error hk hp ht hδ (f := fun q => f q - coeff R a b q) hh s
  simp only [mul_sub, Finset.sum_sub_distrib] at he
  have h3 : ‖z * coeff R a b p - z * f p‖ ≤ δ := by
    rw [← mul_sub, norm_mul, norm_sub_rev]
    exact (mul_le_of_le_one_left (norm_nonneg _) hz).trans h2
  rw [dist_eq_norm] at hs ⊢
  have hc : δ * (M + (1 + t⁻¹) + 1) = ε / 2 := div_mul_cancel₀ _ (by positivity)
  have tri (x y z : ℂ) : ‖x - z‖ ≤ ‖x - y‖ + ‖y - z‖ := by
    simpa only [dist_eq_norm] using dist_triangle x y z
  refine (tri _ (∑ q ∈ s, K (p - q) * coeff R a b q) _).trans_lt ?_
  apply lt_of_le_of_lt (add_le_add he (tri _ (z * coeff R a b p) _))
  linarith only [hc,hs,h3]

theorem TestField.reproduces {n : ℕ} {Z : Cell d} {P : Places Z R n}
    (h : TestField P K) {A b : ℝ} (hZ : Z.Local A b) (hk : WeightedSum R t E K M)
    (hp : p ∈ E) (ht : 0 < t) {f g : Coeff d}
    (hf : Dirichlet R (P.set Z.U) f) (hg : Dirichlet R (P.set Z.G) g) :
    HasSum (fun q => K (p - q) * (f + g) q) (f p) := by
  have ho : IsOpen (P.set Z.G) := isOpen_iUnion fun i =>
    (P.move i).toHomeomorph.isOpenMap _ hZ.outer
  have hi : P.set Z.G ⊆ cube d R :=
    iUnion_subset fun i => (image_mono hZ.sub).trans (P.inside i)
  have hd : Disjoint (P.set Z.U) (P.set Z.G) := by
    apply disjoint_iUnion_left.mpr
    intro i
    apply disjoint_iUnion_right.mpr
    intro j
    by_cases hij : i = j
    · subst j
      exact disjoint_image_of_injective (P.move i).injective hZ.disjoint
    exact (P.disjoint hij).mono (image_mono hZ.inner) (image_mono hZ.sub)
  have h1 := h.1.extend (by simp) hk hp ht hf
  have h2 := (h.2 _ ho hi hd).extend (by simp) hk hp ht hg
  simpa [mul_add] using h1.add h2

end Packing.Filler
