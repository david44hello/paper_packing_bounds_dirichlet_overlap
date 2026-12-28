-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Section 3. Transverse Riemann sums via a union of vertical boxes.
module
public import Packing.Stability.Lattice
public import Packing.Stability.CutoffTrace

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal Asymptotics
namespace Packing.Stability
open Classical
variable {d : ℕ} {F S : Set (X d)} {M : ℝ} {U : X d → ℝ}

namespace FreeTrace
open Metric Radial
variable {R : ℝ} {n : Lattice (d+1)} {x : X (d+1)}

def mesh (R : ℝ) := 2 * Real.pi / R

def height (R : ℝ) (n : Lattice (d+1)) : ℝ :=
  if ∀ i : Fin (d+1), i.val = 0 → n i = 0 then Real.sqrt (1 - ‖wave R n‖^2) else 0

def lower (R : ℝ) (n : Lattice (d+1)) : Fin (d+1) → ℝ :=
  Fin.cons (-height R n) fun i => wave R n i.succ

def upper (R : ℝ) (n : Lattice (d+1)) : Fin (d+1) → ℝ :=
  Fin.cons (height R n) fun i => wave R n i.succ + mesh R

def column (R : ℝ) (n : Lattice (d+1)) : Set (X (d+1)) :=
  WithLp.ofLp ⁻¹' (Set.univ.pi fun i => Ico (lower R n i) (upper R n i))

def solid (d : ℕ) (R : ℝ) := ⋃ n : Lattice (d+1), column R n

theorem mesh_pos (hr : 0 < R) : 0 < mesh R := by unfold mesh; positivity

theorem height_nonneg (R : ℝ) (n : Lattice (d+1)) : 0 ≤ height R n := by
  unfold height
  split <;> positivity

theorem in_column : x ∈ column R n ↔ x 0 ∈ Ico (-height R n) (height R n) ∧
    ∀ i : Fin d, x i.succ ∈ Ico (wave R n i.succ) (wave R n i.succ + mesh R) := by
  simp [column, Set.pi, Fin.forall_fin_succ, lower, upper]

theorem measurable_column (R : ℝ) (n : Lattice (d+1)) : MeasurableSet (column R n) :=
  (MeasurableSet.univ_pi fun _ => measurableSet_Ico).preimage
    (PiLp.volume_preserving_ofLp (Fin (d+1))).measurable

theorem vol_column (hr : 0 < R) (n : Lattice (d+1)) :
    vol (column R n) = 2 * height R n * mesh R ^ d := by
  have hle : lower R n ≤ upper R n := by
    intro i
    cases i using Fin.cases with
    | zero => simpa [lower,upper] using neg_le_self (height_nonneg R n)
    | succ i => simp [lower,upper,(mesh_pos hr).le]
  have hm : MeasurableSet (Set.univ.pi fun i => Ico (lower R n i) (upper R n i)) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Ico
  rw [vol,column,(PiLp.volume_preserving_ofLp _).measure_preimage hm.nullMeasurableSet,
    Real.volume_pi_Ico_toReal hle, Fin.prod_univ_succ]
  simp [lower,upper,two_mul]

theorem first_zero (hx : x ∈ column R n) : n 0 = 0 := by
  have h := (in_column.mp hx).1
  by_contra hn
  have hz : height R n = 0 := ite_eq_right fun hh => hn (hh 0 rfl)
  rw [hz,neg_zero] at h
  exact h.2.not_ge h.1

theorem disjoint_columns (d : ℕ) (hr : 0 < R) :
    Pairwise (fun n m : Lattice (d+1) => Disjoint (column R n) (column R m)) := by
  intro n m hnm
  rw [Set.disjoint_left]
  intro x hn hm
  apply hnm
  ext i
  cases i using Fin.cases with
  | zero => exact (first_zero hn).trans (first_zero hm).symm
  | succ i =>
    have hfloor {k : Lattice (d+1)} (hk : x ∈ column R k) :
        ⌊x i.succ / mesh R⌋ = k i.succ := by
      have hki : x i.succ ∈ Ico (mesh R * (k i.succ : ℝ))
          (mesh R * (k i.succ : ℝ) + mesh R) := (in_column.mp hk).2 i
      rw [Int.floor_eq_iff]
      constructor
      · rw [le_div_iff₀' (mesh_pos hr)]
        exact hki.1
      · rw [div_lt_iff₀' (mesh_pos hr), mul_add, mul_one]
        exact hki.2
    exact (hfloor hn).symm.trans (hfloor hm)

def sample (R : ℝ) (n : Lattice (d+1)) (x : X (d+1)) : X (d+1) :=
  WithLp.toLp 2 (Fin.cons (x 0) fun i => wave R n i.succ)

def error (d : ℕ) (R : ℝ) := Real.sqrt d * mesh R

theorem sample_dist (hr : 0 < R)
    (hx : ∀ i : Fin d, x i.succ ∈ Ico (wave R n i.succ) (wave R n i.succ + mesh R)) :
    dist x (sample R n x) ≤ error d R := by
  have hp := mesh_pos hr
  rw [dist_eq_norm,error]
  apply le_of_sq_le_sq _ (by positivity)
  rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_succ,mul_pow, Real.sq_sqrt (by positivity)]
  simp only [PiLp.sub_apply, sample, Fin.cons_zero, sub_self,
    norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add, Fin.cons_succ]
  refine le_trans (Finset.sum_le_sum (g := fun _ => mesh R ^ 2) ?_) (by simp)
  intro i _
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (hx i).1)]
  exact pow_le_pow_left₀ (sub_nonneg.mpr (hx i).1) (by linarith [(hx i).2]) 2

theorem sample_sq (hn : n 0 = 0) (x : X (d+1)) :
    ‖sample R n x‖^2 = (x 0)^2 + ‖wave R n‖^2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,Fin.sum_univ_succ,
    Fin.sum_univ_succ (f := fun i => ‖wave R n i‖^2)]
  simp [sample,wave,hn,Real.norm_eq_abs]


theorem height_eq (hn : n 0 = 0) (R : ℝ) :
    height R n = Real.sqrt (1 - ‖wave R n‖^2) := by
  exact ite_eq_left (fun i hi => by rw [show i = 0 from Fin.ext hi]; exact hn)

theorem outer (d : ℕ) (hr : 0 < R) :
    solid d R ⊆ ball 0 (1 + error d R + mesh R) := by
  intro x hx
  obtain ⟨n,hn⟩ := Set.mem_iUnion.mp hx
  obtain ⟨ht,hi⟩ := in_column.mp hn
  have hz := first_zero hn
  rw [height_eq hz] at ht
  have hp : 0 < Real.sqrt (1 - ‖wave R n‖^2) := by linarith [ht.1,ht.2]
  have hs : ‖sample R n x‖^2 ≤ 1 := by
    rw [sample_sq hz]
    have hle := pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨ht.1,ht.2.le⟩) 2
    rw [sq_abs, Real.sq_sqrt (Real.sqrt_pos.mp hp).le] at hle
    linarith
  have h : dist (sample R n x) 0 ≤ 1 := by rw [dist_zero_right]; nlinarith
  exact mem_ball.mpr ((dist_triangle x (sample R n x) 0).trans_lt
    (by linarith [mesh_pos hr,sample_dist hr hi]))

theorem inner_ball (d : ℕ) (hr : 0 < R) : ball 0 (1 - error d R) ⊆ solid d R := by
  intro x hx
  have hp := mesh_pos hr
  let n : Lattice (d+1) := Fin.cons 0 fun i => ⌊x i.succ / mesh R⌋
  have hn : n 0 = 0 := by simp [n]
  have hi (i : Fin d) : x i.succ ∈ Ico (wave R n i.succ) (wave R n i.succ + mesh R) := by
    change x i.succ ∈ Ico (mesh R * (n i.succ : ℝ)) (mesh R * (n i.succ : ℝ) + mesh R)
    have ht : ⌊x i.succ / mesh R⌋ = n i.succ := by simp [n]
    rw [Int.floor_eq_iff,le_div_iff₀' hp,div_lt_iff₀' hp,mul_add,mul_one] at ht
    exact ht
  have hs : ‖sample R n x‖ < 1 := by
    rw [mem_ball,dist_zero_right] at hx
    have ht := dist_triangle (sample R n x) x 0
    rw [dist_zero_right, dist_zero_right, dist_comm (sample R n x)] at ht
    linarith [sample_dist hr hi]
  have hs' := pow_lt_pow_left₀ hs (norm_nonneg _) (by decide : 2 ≠ 0)
  rw [sample_sq hn,one_pow] at hs'
  have hlt : |x 0| < Real.sqrt (1 - ‖wave R n‖^2) := by
    apply Real.lt_sqrt_of_sq_lt
    rw [sq_abs]
    linarith
  refine Set.mem_iUnion.mpr ⟨n,in_column.mpr ⟨?_,hi⟩⟩
  rw [height_eq hn]
  exact ⟨(abs_lt.mp hlt).1.le,(abs_lt.mp hlt).2⟩

theorem solid_vol (d : ℕ) (hr : 0 < R) :
    vol (solid d R) = 2 * (2 * Real.pi)^d * freeTrace (d+1) R := by
  have hb := isBounded_ball.subset (outer d hr)
  have hfin (n : Lattice (d+1)) : volume (column R n) ≠ ⊤ :=
    (hb.subset (subset_iUnion (column R) n)).measure_lt_top.ne
  rw [vol, solid, measure_iUnion (disjoint_columns d hr) (measurable_column R),
    ENNReal.tsum_toReal_eq hfin]
  change (∑' n : Lattice (d+1), vol (column R n)) = _
  simp_rw [vol_column hr, tsum_mul_right, tsum_mul_left]
  change 2 * (∑' n : Lattice (d+1), height R n) * mesh R^d =
    2 * (2 * Real.pi)^d * ((∑' n : Lattice (d+1), height R n) / R^d)
  rw [mesh,div_pow]
  ring

theorem solid_limit (d : ℕ) : Tendsto (vol ∘ solid d) atTop (𝓝 (unitVol (d+1))) := by
  have hm : Tendsto mesh atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have he : Tendsto (error d) atTop (𝓝 0) := by
    change Tendsto (fun R => Real.sqrt d * mesh R) atTop (𝓝 0)
    simpa using hm.const_mul (Real.sqrt d)
  have hi : Tendsto (fun R => (1 - error d R)^(d+1) * unitVol (d+1)) atTop (𝓝 (unitVol (d+1))) :=
    by simpa using ((he.const_sub 1).pow (d+1)).mul_const (unitVol (d+1))
  have ho : Tendsto (fun R => (1 + error d R + mesh R)^(d+1) * unitVol (d+1))
      atTop (𝓝 (unitVol (d+1))) := by
    simpa using (((he.const_add 1).add hm).pow (d+1)).mul_const (unitVol (d+1))
  have hboth : ∀ᶠ R : ℝ in atTop, 0 < R ∧ error d R < 1 :=
    (eventually_gt_atTop 0).and (he.eventually (gt_mem_nhds one_pos))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hi ho
  · filter_upwards [hboth] with R hR
    rw [← vol_ball (0 : X (d+1)) (sub_pos.mpr hR.2)]
    exact measureReal_mono (inner_ball d hR.1) (isBounded_ball.subset (outer d hR.1)).measure_lt_top.ne
  · filter_upwards [hboth] with R hR
    have hm' := mesh_pos hR.1
    have he' : 0 ≤ error d R := mul_nonneg (Real.sqrt_nonneg _) hm'.le
    rw [← vol_ball (0 : X (d+1)) (by positivity : 0 < 1 + error d R + mesh R)]
    exact measureReal_mono (outer d hR.1) measure_ball_lt_top.ne


theorem unitVol_eq (d : ℕ) [NeZero d] : unitVol d = (2 * Real.pi)^d * L d := by
  have he : (4 * Real.pi) ^ ((d:ℝ)/2) = (2 * Real.sqrt Real.pi)^d := by
    rw [show (d:ℝ)/2 = (1/2:ℝ)*d by ring,
      Real.rpow_mul_natCast (by positivity), ← Real.sqrt_eq_rpow,
      Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by norm_num]
  have hg := Real.Gamma_pos_of_pos (by positivity : 0 < (d:ℝ)/2 + 1)
  rw [unitVol, vol, EuclideanSpace.volume_ball (Fin d), Fintype.card_fin,
    ENNReal.ofReal_one, one_pow, one_mul, ENNReal.toReal_ofReal (by positivity),
    L, Weyl, add_zero, Real.Gamma_one, he, add_comm (1:ℝ)]
  field_simp
  rw [← mul_pow, mul_left_comm (Real.sqrt Real.pi) 2, ← sq, Real.sq_sqrt Real.pi_pos.le]

theorem limit (hd : 1 ≤ d) : Tendsto (freeTrace d) atTop (𝓝 (Real.pi * L d)) := by
  cases d with
  | zero => omega
  | succ d =>
    have h := (solid_limit d).div_const (2 * (2*Real.pi)^d)
    rw [unitVol_eq, pow_succ,
      show (2*Real.pi)^d * (2*Real.pi) * L (d+1) / (2 * (2*Real.pi)^d) =
        Real.pi * L (d+1) by field_simp] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with R hR
    simp only [Function.comp_apply,solid_vol d hR]
    field_simp

theorem limits (hd : 1 ≤ d) (κ : Cutoffs) : TraceLimits d κ (traceFloor d) :=
  ⟨limit hd, (eventually_gt_atTop 0).mono fun _ hr => cutoff_lower κ hd hr⟩

end FreeTrace
end Packing.Stability
