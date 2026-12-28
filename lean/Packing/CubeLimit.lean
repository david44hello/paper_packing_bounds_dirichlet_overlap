-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Packing.Fields
public import Packing.Rescale

@[expose] public noncomputable section
open MeasureTheory Bornology Filter Set Topology
open scoped Function
namespace Packing

variable {d m : ℕ} {U : Set (X d)} {k ρ a K : ℝ}

theorem cube_limit (hd : 2 ≤ d) (ho : IsOpen U) (hb : IsBounded U) (hn : U.Nonempty)
    (hk : 0 < k) (hρ : cubeDensity U ρ)
    (h : ∀ R : ℝ, 0 < R → ∀ {m : ℕ} (P : Fin m → Set (X d)),
      copies U (cube d R) P → Pairwise (Disjoint on P) →
      (m : ℝ) * N U (k^2) ≤ L d * (k*R)^d * a + K * loss (cube d (k*R))) :
    ratio U k ρ ≤ a := by
  obtain ⟨m,hm,rfl⟩ := hρ
  have hU := vol_pos ho hb hn
  let f (R : ℝ) := (m R : ℝ)*vol U / R^d
  have hcb : IsCoboundedUnder (· ≤ ·) atTop f := by
    have hl : IsBoundedUnder (· ≥ ·) atTop f := by
      refine ⟨0,?_⟩
      change ∀ᶠ R in atTop, 0 ≤ f R
      filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
      unfold f
      positivity
    exact hl.isCoboundedUnder_le
  have hub : IsBoundedUnder (· ≤ ·) atTop f := by
    refine ⟨1,?_⟩
    change ∀ᶠ R in atTop, f R ≤ 1
    filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
    obtain ⟨P,hP,hpair⟩ := hm R hR
    exact (div_le_one (pow_pos hR d)).mpr
      ((hP.bound ho (cube_bounded d R) hpair).trans_eq (cube_vol d hR))
  obtain ⟨R,hR,hTop⟩ := exists_seq_tendsto_limsup hcb hub
  have hTop' : Tendsto (fun j => k * R j) atTop atTop := hTop.const_mul_atTop hk
  have hloss := (large_cube_loss hd (fun {_} ho hb {_} hk => loss_ratio_dilate ho hb hk)).comp hTop'
  have hle : limsup f atTop * N U (k^2) / (k^d * vol U) ≤ L d * a + K*0 := by
    refine le_of_tendsto_of_tendsto ((hR.mul_const (N U (k^2))).div_const (k^d * vol U))
      ((hloss.const_mul K).const_add (L d * a)) ?_
    filter_upwards [hTop.eventually (eventually_gt_atTop (0:ℝ))] with j hj
    obtain ⟨P,hP,hpair⟩ := hm _ hj
    have hh := (div_le_div_iff_of_pos_right (pow_pos (mul_pos hk hj) d)).mpr (h _ hj P hP hpair)
    change f (R j) * N U (k^2) / (k^d * vol U) ≤
      L d * a + K * (loss (cube d (k*R j)) / (k*R j)^d)
    calc
      _ = (m (R j) : ℝ) * N U (k^2) / (k*R j)^d := by
        unfold f
        rw [mul_pow]
        field_simp
      _ ≤ _ := hh
      _ = _ := by field_simp
  rw [mul_zero,add_zero] at hle
  have hh := (div_le_iff₀ (by positivity)).mp hle
  apply (div_le_iff₀ (mul_pos (mul_pos (L_pos d) (pow_pos hk d)) hU)).mpr
  exact hh.trans_eq (by ring)

def finiteFiller (d : ℕ) (c C : ℝ) : Prop :=
  ∀ {m : ℕ} (F S : Set (X d)) (P : Fin m → Set (X d)) (e : Fin m → X d),
    IsOpen F → IsBounded F → IsOpen S → IsBounded S →
    F ⊆ S → 0 < vol S → pieces F P e →
    ∀ t : ℝ, 0 < t → t < 1 / 32 →
    N F 1 ≤ L d * vol S * (1 - c * t) + C * slow d t * loss S +
      C * t * min (psi d t * torsion F) (chordRate d t * chords P e)

theorem chordRate_nonneg (d : ℕ) {t : ℝ} (ht : 0 < t) : 0 ≤ chordRate d t := by
  unfold chordRate
  split <;> positivity

theorem scale_cost {V R f B k p : ℝ} {m : ℕ} {d n : ℕ}
    (hV : 0 < V) (hk : 0 < k)
    (hvol : (m : ℝ) * V ≤ R^d) (hp : 0 ≤ p)
    (h : f * (k^n * B / V) ≤ p) :
    f * (k^(d+n) * ((m : ℝ) * B)) ≤ p * (k*R)^d := by
  calc
    _ = (f * (k^n * B / V)) * (k^d * ((m : ℝ) * V)) := by rw [pow_add]; field_simp
    _ ≤ p * (k^d * R^d) := by gcongr
    _ = _ := by rw [mul_pow]

end Packing
