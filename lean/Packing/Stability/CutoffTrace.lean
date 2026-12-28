-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Section 3. A positive transverse trace from a lattice box.
module
public import Packing.Stability.Torus

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal Asymptotics
namespace Packing.Stability
open Classical
variable {d : ℕ} {F S : Set (X d)} {M : ℝ} {U : X d → ℝ}

variable {R : ℝ}

def cutoffEntry (κ : Cutoffs) (R : ℝ) (n : Lattice d) : ℝ :=
  if ∀ i : Fin d, i.val = 0 → n i = 0 then κ.P (‖wave R n‖^2)^2 else 0

theorem summable_cutoff (κ : Cutoffs) (d : ℕ) (hr : 0 < R) :
    Summable (fun n : Lattice d => cutoffEntry κ R n) := by
  refine summable_of_hasFiniteSupport ((Set.finite_Icc
    (fun _ : Fin d => -⌈R⌉) (fun _ : Fin d => ⌈R⌉)).subset ?_)
  intro n hn
  have hnorm : ‖wave R n‖ < 1 := by
    by_contra! h
    have hz := κ.far (‖wave R n‖^2) (by nlinarith)
    exact hn (by simp [cutoffEntry, hz])
  have hcomp (i : Fin d) : -(⌈R⌉ : ℤ) ≤ n i ∧ n i ≤ ⌈R⌉ := by
    have h := (PiLp.norm_apply_le (wave R n) i).trans_lt hnorm
    change ‖2 * Real.pi / R * (n i : ℝ)‖ < 1 at h
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (by positivity : 0 < 2 * Real.pi / R),
      div_mul_eq_mul_div, div_lt_iff₀ hr] at h
    have hc : |(n i : ℝ)| ≤ ↑⌈R⌉ := by
      nlinarith [Int.le_ceil R, Real.pi_gt_three,abs_nonneg (n i : ℝ)]
    exact_mod_cast (abs_le.mp hc)
  exact ⟨fun i => (hcomp i).1, fun i => (hcomp i).2⟩

def boxPoint {m : ℕ} (x : Fin d → Fin m) : Lattice (d+1) :=
  Fin.cons 0 (fun i => (x i).val)

theorem boxPoint_inj (d m : ℕ) : Function.Injective (boxPoint (m := m) (d := d)) := by
  intro x y h
  ext i
  have he := congrFun h i.succ
  simpa [boxPoint] using he

def traceScale (d : ℕ) : ℝ := (8 * Real.pi * (d:ℝ))⁻¹

theorem box_inside (κ : Cutoffs) (hr : 0 < R) {m : ℕ} (x : Fin d → Fin m)
    (hm : ∀ i, ((x i).val:ℝ) ≤ traceScale (d+1)*R) : cutoffEntry κ R (boxPoint x) = 1 := by
  have hd : 0 < ((d+1 : ℕ):ℝ) := by positivity
  have hv (i : Fin (d+1)) :
      ‖wave R (boxPoint x) i‖ ≤ 1 / (4 * ((d+1 : ℕ):ℝ)) := by
    cases i using Fin.cases with
    | zero =>
      simp only [wave, WithLp.ofLp_toLp, boxPoint, Fin.cons_zero, Int.cast_zero, mul_zero, norm_zero]
      positivity
    | succ i =>
      have hmp := hm i
      change ‖2 * Real.pi / R * ((boxPoint x i.succ):ℝ)‖ ≤ _
      simp only [boxPoint,Fin.cons_succ, Int.cast_natCast]
      rw [Real.norm_of_nonneg (by positivity)]
      exact (mul_le_mul_of_nonneg_left hmp (by positivity : 0 ≤ 2 * Real.pi / R)).trans_eq
        (by unfold traceScale; field_simp; norm_num)
  have hsq : ‖wave R (boxPoint x)‖ ^ 2 ≤ (1/4 : ℝ)^2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hv i) 2).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
    field_simp
    norm_num
  have h0 (i : Fin (d+1)) (hi : i.val = 0) : boxPoint x i = 0 := by
    rw [show i = 0 from Fin.ext hi]
    simp [boxPoint]
  rw [cutoffEntry, ite_eq_left h0, κ.near _ hsq, one_pow]

def traceFloor (d : ℕ) := traceScale d ^ (d-1)

theorem traceFloor_pos (hd : 1 ≤ d) : 0 < traceFloor d := by
  have hd' : 0 < d := hd
  unfold traceFloor traceScale
  positivity

theorem cutoff_lower (κ : Cutoffs) (hd : 1 ≤ d) (hr : 0 < R) :
    traceFloor d ≤ cutoffTrace d κ R := by
  cases d with
  | zero => omega
  | succ d =>
    let m := ⌈traceScale (d+1) * R⌉₊
    let S : Finset (Lattice (d+1)) :=
      Finset.univ.image (boxPoint (d := d) (m := m))
    have hc : S.card = m^d := by
      rw [Finset.card_image_of_injective _ (boxPoint_inj d m)]
      simp
    have hm : traceScale (d+1) * R ≤ m := Nat.le_ceil _
    have ht : 0 < traceScale (d+1) := by unfold traceScale; positivity
    have he (n) (hn : n ∈ S) : cutoffEntry κ R n = 1 := by
      obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hn
      refine box_inside κ hr x fun i => ?_
      exact (Nat.lt_ceil.mp (show (x i).val < ⌈traceScale (d+1) * R⌉₊ from (x i).isLt)).le
    unfold traceFloor cutoffTrace
    simp only [Nat.add_sub_cancel]
    apply (le_div_iff₀ (pow_pos hr d)).mpr
    change _ ≤ ∑' n : Lattice (d+1), cutoffEntry κ R n
    refine le_trans ?_ ((summable_cutoff κ _ hr).sum_le_tsum S (by
      intro n _
      unfold cutoffEntry
      split <;> positivity))
    rw [Finset.sum_congr rfl he, Finset.sum_const, nsmul_eq_mul, mul_one, hc, Nat.cast_pow,
      ← mul_pow]
    exact pow_le_pow_left₀ (mul_pos ht hr).le hm _

end Packing.Stability
