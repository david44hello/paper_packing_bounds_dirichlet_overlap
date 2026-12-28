-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Repeated Fourier trials for the cube estimate in section 3.
module
public import Packing.Core
public import Packing.Recovery
public import Packing.Stability.Statement

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ComplexConjugate InnerProductSpace
namespace Packing.RepeatedTrials
open Classical Stability
variable {d n k r : ℕ} {R b A δ M : ℝ}

open scoped Function
variable {F S : Set (X d)}

structure Tiles (F S : Set (X d)) (R : ℝ) (n : ℕ) where
  move : Fin n → X d ≃ᵢ X d
  inside : ∀ i, move i '' F ⊆ cube d R
  disjoint : Pairwise (Disjoint on fun i => move i '' F)
  vol_eq : R ^ d = (n : ℝ) * vol S
  nonempty : 0 < n

theorem tiles (hfs : Enclosed F S) (hs : IsCube S) :
    ∃ᶠ R in atTop, 0 < R ∧ ∃ n, Nonempty (Tiles F S R n) := by
  obtain ⟨s,hs,φ,hS⟩ := hs
  have hv : vol S = s^d := by rw [hS,motion_vol _ (cube_open d s),cube_vol _ hs]
  have hh : φ.symm '' F ⊆ cube d s := by
    have h := image_mono (f := φ.symm) hfs.sub
    rwa [hS, Motion.undo] at h
  have ht : Tendsto (fun k : ℕ => (k:ℝ) * s) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hs
  refine ht.frequently (Eventually.frequently ?_)
  filter_upwards [eventually_gt_atTop 0] with k hk
  let e : Fin (k^d) ≃ (Fin d → Fin k) :=
    (Fintype.equivFinOfCardEq (by simp)).symm
  let corner := fun (i : Fin (k^d)) => (WithLp.toLp 2 fun j => (e i j : ℝ) * s : X d)
  let f := fun i => φ.symm.trans (IsometryEquiv.addRight (corner i))
  have hi (i : Fin (k^d)) (x : X d) (hx : x ∈ f i '' F) (j : Fin d) :
      (e i j : ℝ) * s < x j ∧ x j < ((e i j : ℝ)+1) * s := by
    obtain ⟨y,hy,rfl⟩ := hx
    have hy' := hh (mem_image_of_mem φ.symm hy) j
    change _ < φ.symm y j + (e i j : ℝ)*s ∧ φ.symm y j + (e i j : ℝ)*s < _
    constructor <;> linarith [hy'.1,hy'.2]
  refine ⟨by positivity,k^d,⟨⟨f,?_,?_,?_,by positivity⟩⟩⟩
  · intro i x hx j
    have hji : (e i j : ℝ) + 1 ≤ k := by exact_mod_cast (e i j).isLt
    exact ⟨lt_of_le_of_lt (by positivity) (hi i x hx j).1,
      (hi i x hx j).2.trans_le (mul_le_mul_of_nonneg_right hji hs.le)⟩
  · intro i l hil
    apply disjoint_left.mpr
    intro x hx hy
    apply hil
    apply e.injective
    ext j
    have h1 := hi i x hx j
    have h2 := hi l x hy j
    have h3 : (e i j : ℝ) < (e l j : ℝ) + 1 :=
      lt_of_mul_lt_mul_right (h1.1.trans h2.2) hs.le
    have h4 : (e l j : ℝ) < (e i j : ℝ) + 1 :=
      lt_of_mul_lt_mul_right (h2.1.trans h1.2) hs.le
    norm_cast at h3 h4
    omega
  · rw [mul_pow,hv,Nat.cast_pow]

namespace Tiles

def part (T : Tiles F S R n) (i : Fin n) := T.move i '' F
def domain (T : Tiles F S R n) := ⋃ i, T.part i

theorem enclosed (T : Tiles F S R n) (hR : 0 < R) (hfs : Enclosed F S) :
    Enclosed T.domain (cube d R) :=
  ⟨isOpen_iUnion (fun i => (T.move i).toHomeomorph.isOpenMap F hfs.inner),
    cube_open d R,cube_bounded d R,iUnion_subset T.inside,by rw [cube_vol d hR]; positivity⟩

theorem z_le (T : Tiles F S R n) (hR : 0 < R) (hfs : Enclosed F S) :
    z F S ≤ z T.domain (cube d R) := by
  have h := T.enclosed hR hfs
  have hcop : copies F (cube d R) T.part :=
    fun i => ⟨T.inside i,T.move i,rfl⟩
  have hh : vol T.domain - loss T.domain ≤ n * (vol F - loss F) :=
    retained_volume (F := T.part) hcop hfs.inner hfs.inner_bounded h.bounded
      (hcop.opens hfs.inner) (fun _ => Subset.rfl) T.disjoint zero_lt_one
  rw [z,z,hfs.volume_eq,h.volume_eq,le_div_iff₀ h.positive,cube_vol d hR,T.vol_eq,
    mul_left_comm,div_mul_cancel₀ _ hfs.positive.ne']
  linarith only [hh]

end Tiles

end Packing.RepeatedTrials
