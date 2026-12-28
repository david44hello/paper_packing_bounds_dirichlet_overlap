-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Packing.Container
public import Packing.Isometries
public import Packing.LargeCube
public import Packing.Choice
public import Packing.Filler.Statement

@[expose] public noncomputable section
open MeasureTheory Bornology Filter Set Topology
open scoped Function
namespace Packing

open scoped Pointwise

variable {d m : ℕ} {U S : Set (X d)} {P : Fin m → Set (X d)} {k : ℝ}

def RigidCounts (d : ℕ) : Prop := ∀ (f : X d ≃ᵢ X d) (U : Set (X d)),
    IsOpen U → IsBounded U → ∀ E : ℝ, N (f '' U) E = N U E
def RigidTorsion (d : ℕ) : Prop := ∀ (f : X d ≃ᵢ X d) (U : Set (X d)),
    IsOpen U → IsBounded U → torsion (f '' U) = torsion U
def ChordScaling (d : ℕ) : Prop := ∀ {U : Set (X d)} {e : X d}, ‖e‖ = 1 →
    ∀ {k : ℝ}, 0 < k → chord (dilate k U) e = k^(d+1) * chord U e

theorem copies.count_le (hN : CountScaling d) (hR : RigidCounts d) (hsum : CountSum d)
    (h : copies U S P) (ho : IsOpen U) (hb : IsBounded U) (hs : IsBounded S)
    (hp : Pairwise (Disjoint on P)) (hk : 0 < k) :
    (m : ℝ) * N U (k^2) ≤ N (dilate k (⋃ i, P i)) 1 := by
  have hh (i) : N (P i) (k^2) = N U (k^2) := by
    obtain ⟨f,hf⟩ := (h i).2
    rw [hf,hR f U ho hb]
  have hpb := fun i => hs.subset (h i).1
  rw [hN (isOpen_iUnion (h.opens ho)) (isBounded_iUnion.mpr hpb) hk, mul_one]
  refine le_trans (le_of_eq ?_) (hsum (h.opens ho) hpb hp (k^2))
  rw [Finset.sum_congr rfl (fun i _ => hh i)]
  simp

theorem copies.fields (hd : 2 ≤ d) (hT : TorsionScaling d) (hR : RigidTorsion d)
    (hB : ChordScaling d) (h : copies U S P) (ho : IsOpen U) (hb : IsBounded U)
    (hs : IsBounded S) (hp : Pairwise (Disjoint on P)) (hk : 0 < k)
    (e : X d) (he : ‖e‖ = 1) :
    let F := dilate k (⋃ i, P i)
    torsion F ≤ k^(d+2) * ((m : ℝ) * torsion U) ∧
    ∃ u : Fin m → X d, pieces F (fun i => dilate k (P i)) u ∧
      chords (fun i => dilate k (P i)) u = k^(d+1) * ((m : ℝ) * chord U e) := by
  have hpb := fun i => hs.subset (h i).1
  have hpo := h.opens ho
  choose f hf using fun i => (h i).2
  constructor
  · rw [hT (isOpen_iUnion hpo) (isBounded_iUnion.mpr hpb) hk]
    apply mul_le_mul_of_nonneg_left _ (pow_pos hk _).le
    refine (torsion_union_le (by omega) hpo hpb hp).trans ?_
    have heq (i) : torsion (P i) = torsion U := by rw [hf i,hR _ U ho hb]
    simp [heq]
  · let u := fun i => (f i).toRealLinearIsometryEquiv e
    have hu (i) : ‖u i‖ = 1 := ((f i).toRealLinearIsometryEquiv.norm_map e).trans he
    refine ⟨u, ⟨fun i => ⟨(hpo i).smul₀ hk.ne', (hpb i).smul₀ k,hu i⟩, ?_, ?_⟩, ?_⟩
    · intro i j hij
      rw [Function.onFun,Set.disjoint_left]
      rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,heq⟩
      have hyx : y = x := by
        simpa [smul_smul, hk.ne'] using congrArg (fun p : X d => k⁻¹ • p) heq
      exact Set.disjoint_left.mp (hp hij) hx (hyx ▸ hy)
    · exact image_iUnion
    · have heq (i) : chord (dilate k (P i)) (u i) = k^(d+1) * chord U e := by
        rw [hB (hu i) hk,hf i,motion_chord _ ho]
      simp [chords, heq]
      ring

end Packing
