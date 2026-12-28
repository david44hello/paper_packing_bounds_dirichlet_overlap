-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Sharp free frequency cost by disjoint rectangular cells and the Euclidean volume formula.
module
public import Packing.Core
public import Packing.Filler.Lattice

@[expose] public noncomputable section
open MeasureTheory Set
namespace Packing.Filler

open Metric Filter Topology
open scoped Function

namespace Free

variable {d n : ℕ} {R t : ℝ}

def mesh (d : ℕ) (R : ℝ) := Real.sqrt d * (2 * Real.pi / R)

def box (R : ℝ) (k : Lattice d) : Set (X d) :=
  {x | ∀ i, x i ∈ Ioo (frequency R k i) (frequency R k i + 2 * Real.pi / R)}

theorem box_open (R : ℝ) (k : Lattice d) : IsOpen (box R k) := by
  simp only [box, ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (EuclideanSpace.proj i).continuous

theorem box_vol (hR : 0 < R) (k : Lattice d) :
    vol (box R k) = (2 * Real.pi / R) ^ d := by
  let a := fun i => frequency R k i
  let b := fun i => a i + 2 * Real.pi / R
  let T := univ.pi (fun i => Ioo (a i) (b i))
  have hm : MeasurableSet T := MeasurableSet.univ_pi fun _ => measurableSet_Ioo
  have he : box R k = WithLp.ofLp ⁻¹' T := by ext x; simp [box, T, a, b, Set.pi]
  rw [vol, he, (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage hm.nullMeasurableSet]
  have hab : a ≤ b := fun _ => le_add_of_nonneg_right (by positivity)
  simpa [T, b, div_pow] using Real.volume_pi_Ioo_toReal hab

theorem box_separated (hR : 0 < R) :
    Pairwise (Disjoint on (box R : Lattice d → Set (X d))) := by
  intro k l hkl
  apply Set.disjoint_left.mpr
  intro x hk hl
  apply hkl
  funext i
  have hgap (a c : Lattice d) (ha : x ∈ box R a) (hc : x ∈ box R c) : a i ≤ c i := by
    have hx := (ha i).1.trans (hc i).2
    change 2 * Real.pi * (a i : ℝ) / R <
      2 * Real.pi * (c i : ℝ) / R + 2 * Real.pi / R at hx
    rw [← add_div] at hx
    have h : (a i : ℝ) < c i + 1 := by
      apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ 2 * Real.pi)
      linarith only [(div_lt_div_iff_of_pos_right hR).mp hx]
    have : a i < c i + 1 := by exact_mod_cast h
    omega
  exact le_antisymm (hgap _ _ hk hl) (hgap _ _ hl hk)

theorem box_close (hR : 0 < R) (k : Lattice d) {x : X d} (hx : x ∈ box R k) :
    dist x (frequency R k) ≤ mesh d R := by
  rw [dist_eq_norm, mesh, ← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow,
    Real.sq_sqrt (by positivity), EuclideanSpace.real_norm_sq_eq]
  have hu (i : Fin d) : ((x - frequency R k) i) ^ 2 ≤ (2 * Real.pi / R) ^ 2 := by
    exact pow_le_pow_left₀ (sub_nonneg.mpr (hx i).1.le)
      (sub_le_iff_le_add'.mpr (hx i).2.le) 2
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hu i)

theorem count (hR : 0 < R) {p : Fin n → Lattice d} (hi : Function.Injective p)
    {S : Set (X d)} (hs : volume S ≠ ⊤)
    (hh : ∀ i x, dist x (frequency R (p i)) ≤ mesh d R → x ∈ S) :
    (n : ℝ) * (2 * Real.pi) ^ d ≤ vol S * R ^ d := by
  let U := fun i => box R (p i)
  have hu : (⋃ i, U i) ⊆ S := iUnion_subset fun i x hx => hh i x (box_close hR _ hx)
  have he : (∑ i, vol (U i)) ≤ vol S := by
    change (∑ i, volume.real (U i)) ≤ _
    rw [← measureReal_iUnion_fintype ((box_separated hR).comp_of_injective hi)
      (fun _ => (box_open _ _).measurableSet)
      (fun i => measure_ne_top_of_subset ((subset_iUnion U i).trans hu) hs)]
    exact measureReal_mono hu hs
  simp only [U, box_vol hR, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, div_pow, ← mul_div_assoc] at he
  exact (div_le_iff₀ (by positivity)).mp he

theorem unit_ball (hd : 1 ≤ d) : ballCost d 1 = L d * (2 * Real.pi) ^ d := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have he : (4 * Real.pi) ^ ((d : ℝ) / 2) = (2 * Real.sqrt Real.pi) ^ d := by
    rw [show (d : ℝ) / 2 = (1 / 2 : ℝ) * d by ring, Real.rpow_mul_natCast (by positivity),
      ← Real.sqrt_eq_rpow, Real.sqrt_mul (by norm_num)]
    norm_num
  unfold ballCost vol L Weyl
  rw [EuclideanSpace.volume_ball (Fin d), Fintype.card_fin, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by positivity),
    one_pow, one_mul, add_zero, Real.Gamma_one, add_comm (1 : ℝ), he]
  rw [div_mul_eq_mul_div, one_mul, div_eq_div_iff (by positivity) (by positivity)]
  rw [← mul_assoc, ← mul_pow, show Real.sqrt Real.pi * (2 * Real.sqrt Real.pi) =
    2 * Real.pi by nlinarith [Real.sq_sqrt Real.pi_pos.le]]

theorem closed_ball (hd : 1 ≤ d) {r : ℝ} (hr : 0 < r) :
    vol (closedBall (0 : X d) r) = L d * r ^ d * (2 * Real.pi) ^ d := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have he := ball_scale (0 : X d) hr 1
  rw [mul_one, unit_ball hd] at he
  unfold vol at *
  rw [Measure.addHaar_closedBall_eq_addHaar_ball, he]
  ring

theorem mesh_limit (d : ℕ) : Tendsto (mesh d) atTop (𝓝 0) := by
  unfold mesh
  simpa only [mul_zero] using (tendsto_const_nhds (x := Real.sqrt d)).mul
    ((tendsto_const_nhds (x := 2 * Real.pi)).div_atTop (show Tendsto (fun r : ℝ => r) atTop atTop from tendsto_id))

theorem free_bound (hd : 1 ≤ d) (ht : 0 < t) (ht' : t < 1 / 32)
    (Q : Set (X d)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R in atTop, ∀ (copies n : ℕ), R ^ d = copies * vol Q →
      ∀ p : Fin n → Lattice d, Function.Injective p → (∀ i, ‖frequency R (p i)‖ ^ 2 ≤ 1 - t) →
      (n : ℝ) ≤ copies * (density d (1 - t) * vol Q + ε) := by
  have ht0 : 0 < 1 - t := by linarith
  let x := Real.sqrt (1 - t)
  have hx : 0 < x := Real.sqrt_pos.mpr ht0
  have he : L d * x ^ d = density d (1 - t) := by
    unfold x density
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast ht0.le]
    ring_nf
  have htend : Tendsto (fun R => L d * (x + mesh d R) ^ d * vol Q) atTop
      (𝓝 (density d (1 - t) * vol Q)) := by
    simpa only [zero_mul, add_zero, he] using
      (((tendsto_const_nhds (x := x)).add (mesh_limit d)).pow d).const_mul (L d) |>.mul_const (vol Q)
  filter_upwards [htend.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε)),
    eventually_gt_atTop (0 : ℝ)] with R hr hR
  intro copies n hvol p hi hp
  have hpos : 0 < x + mesh d R := by unfold mesh; positivity
  have hh := count hR hi (S := closedBall 0 (x + mesh d R)) measure_closedBall_lt_top.ne
    (fun i y hy => by
      rw [mem_closedBall, dist_zero_right]
      have hle : ‖frequency R (p i)‖ ≤ x := (Real.le_sqrt (norm_nonneg _) ht0.le).mpr (hp i)
      rw [dist_eq_norm] at hy
      linarith [norm_le_norm_sub_add y (frequency R (p i))])
  rw [closed_ball hd hpos, hvol] at hh
  apply le_of_mul_le_mul_right _ (show 0 < (2 * Real.pi) ^ d by positivity)
  linarith only [hh, mul_le_mul_of_nonneg_right hr.le
    (show 0 ≤ (copies : ℝ) * (2 * Real.pi) ^ d by positivity)]

end Free

end Packing.Filler
