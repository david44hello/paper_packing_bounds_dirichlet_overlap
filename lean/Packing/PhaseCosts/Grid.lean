-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Packing.Core
public import Packing.PhaseCosts.Compression

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
namespace Packing.PhaseCosts
open Classical Stability GramFactor Stability.Fourier Stability.Diagonal
variable {d : ℕ} {R τ M l : ℝ} {κ : Cutoffs} {f U : X d → ℝ}

open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {S : Finset (Stability.Lattice d)} {p : S → ℝ}

variable {n : ℕ} {h : ℝ} {F G : X (d+1) → ℝ}

/-- Uniform grids compress the actual axial averages of the two fields.
The certificate includes the evaluation formula on every test vector. -/
structure Grid (D : Disk d R τ) (κ : Cutoffs) (F G : X (d+1) → ℝ) (n : ℕ) (h : ℝ) where
  s : Steps D.S D.b (D.p κ) R (R * Stability.average R F) (R * Stability.average R G)
    (variation κ * (R * Stability.average R F))
  count : s.n = n
  size : s.h = h
  weval : ∀ j < n, ∀ v : D.S → ℂ, quad (s.W j) v =
    Stability.average R (fun y => bin h j (smoothField κ R F) y * ‖synth R (D.p κ) v y‖^2)
  ueval : ∀ j < n, ∀ v : D.S → ℂ, quad (s.U j) v =
    Stability.average R (fun y => bin h j G y * ‖synth R (S := D.S) (fun _ => 1) v y‖^2)

theorem exists_grid (D : Disk d R τ) (κ : Cutoffs) (hr : 0 < R) (ht : 0 < τ)
    (hf : Potential (cube (d+1) R) F 1) (hu : Potential (cube (d+1) R) G M)
    (hn : 0 < n) (hh : 0 < h) (hR : (n:ℝ)*h = R) : Nonempty (Grid D κ F G n h) := by
  let g := smoothField κ R F
  let a := jump R h g
  obtain ⟨hg,he⟩ := smoothing κ hr hf
  have ha := jump_bounds hr h hg
  let W := fun j => (compress hr (D.p κ) (bin_bounds hh hR (Nat.mod_lt j hn) hg)).some
  let U := fun j => (compress hr (S := D.S) (fun _ => 1)
    (bin_bounds hh hR (Nat.mod_lt j hn) hu)).some
  let H := fun j => (compress hr (D.p κ) (bin_bounds hh hR (Nat.mod_lt j hn) ha)).some
  have hcmp (j) (hj : j < n-1) :
      (W (j+1)).A - (W j).A ≤ (H j).A ∧ (W j).A - (W (j+1)).A ≤ (H j).A := by
    have h1 := bin_bounds hh hR (Nat.mod_lt (j+1) hn) hg
    have h2 := bin_bounds hh hR (Nat.mod_lt j hn) hg
    have h3 := bin_bounds hh hR (Nat.mod_lt j hn) ha
    refine ⟨compression_sub hr h1 h2 h3 (W (j+1)) (W j) (H j) ?_,
      compression_sub hr h2 h1 h3 (W j) (W (j+1)) (H j) ?_⟩
    · rw [Nat.mod_eq_of_lt (show j+1 < n by omega),Nat.mod_eq_of_lt (show j < n by omega)]
      exact (bin_jump hr hh hR hj hg).mono fun _ h' => (le_abs_self _).trans h'
    · rw [Nat.mod_eq_of_lt (show j+1 < n by omega),Nat.mod_eq_of_lt (show j < n by omega)]
      exact (bin_jump hr hh hR hj hg).mono fun _ h' =>
        (le_abs_self _).trans (by rw [abs_sub_comm]; exact h')
  refine ⟨⟨⟨n,hn,h,hh,hR,fun j => (W j).A,fun j => (U j).A,fun j => (H j).A,
    fun j => Stability.average R (bin h j g),fun j => Stability.average R (bin h j G),
    fun j => Stability.average R (bin h j a),fun j _ => (W j).ps,
    fun j _ => Compression.wle D hr ht (W j) (bin_bounds hh hR (Nat.mod_lt j hn) hg),
    fun j _ => (U j).ps,?_,?_,fun j _ => (H j).ps,?_,fun j hj => (hcmp j hj).1,
    fun j hj => (hcmp j hj).2,?_,bin_mass hr hh hR hu,sum_jumps κ hr hh hR hf⟩,
    rfl,rfl,?_,?_⟩⟩
  · intro j hj i
    simpa only [Nat.mod_eq_of_lt hj] using (W j).diag i
  · intro j hj i
    simpa only [Nat.mod_eq_of_lt hj,one_pow,one_mul] using (U j).diag i
  · intro j hj i
    simpa only [Nat.mod_eq_of_lt (show j < n by omega)] using (H j).diag i
  · exact (bin_mass hr hh hR hg).trans (congrArg (R * ·) he)
  · intro j hj v
    simpa only [Nat.mod_eq_of_lt hj] using (W j).eval v
  · intro j hj v
    simpa only [Nat.mod_eq_of_lt hj] using (U j).eval v

end Packing.PhaseCosts
