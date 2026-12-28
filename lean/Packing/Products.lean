-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Packing.Cubes

@[expose] public noncomputable section
open MeasureTheory Bornology Filter Set Topology
open scoped Function
namespace Packing

variable {d n r : ℕ} {B : Set (X n)} {R : ℝ}

theorem box_volume (r : ℕ) (ho : IsOpen B) (hR : 0 < R) :
    vol (productBox B r R) = vol B * R^r := by
  let A := (WithLp.toLp 2 : (Fin n → ℝ) → X n) ⁻¹' B
  let J := Set.pi Set.univ (fun _ : Fin r => Ioo 0 R)
  have ha : MeasurableSet A := ho.measurableSet.preimage (PiLp.volume_preserving_toLp _).measurable
  have hj : MeasurableSet J := MeasurableSet.univ_pi (fun _ => measurableSet_Ioo)
  have h1 := volume_preserving_arrowCongr' (finSumFinEquiv (m := n) (n := r)).symm
    (MeasurableEquiv.refl ℝ) (MeasurePreserving.id _)
  have h2 := volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin n ⊕ Fin r => ℝ)
  have h3 := (h2.comp (h1.comp (PiLp.volume_preserving_ofLp _))).measure_preimage
    (ha.prod hj).nullMeasurableSet
  have h4 : volume (productBox B r R) = (volume.prod volume) (A ×ˢ J) := by
    refine Eq.trans (congrArg volume ?_) h3
    ext x
    change _ ↔ (fun j => x (Fin.castAdd r j)) ∈ A ∧ (fun j => x (Fin.natAdd n j)) ∈ J
    simp [A,J,productBox]
  have h5 : volume A = volume B :=
    (PiLp.volume_preserving_toLp _).measure_preimage ho.measurableSet.nullMeasurableSet
  have h6 : volume J = ENNReal.ofReal R ^ r := by
    rw [show volume J = ∏ _ : Fin r, volume (Ioo 0 R) from
      Measure.pi_pi (fun _ : Fin r => volume) (fun _ => Ioo 0 R)]
    simp [Real.volume_Ioo]
  rw [vol, h4, Measure.prod_prod, h5, h6, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hR.le]
  rfl


theorem box_open (r : ℕ) (ho : IsOpen B) (R : ℝ) : IsOpen (productBox B r R) := by
  let f : X (n+r) → X n := fun x => WithLp.toLp 2 (fun i => x (Fin.castAdd r i))
  let g : X (n+r) → X r := fun x => WithLp.toLp 2 (fun j => x (Fin.natAdd n j))
  have hf : Continuous f := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i =>
    (EuclideanSpace.proj (Fin.castAdd r i)).continuous)
  have hg : Continuous g := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j =>
    (EuclideanSpace.proj (Fin.natAdd n j)).continuous)
  exact (ho.preimage hf).inter ((cube_open r R).preimage hg)

theorem box_bounded (r : ℕ) (hb : IsBounded B) (R : ℝ) :
    IsBounded (productBox B r R) := by
  obtain ⟨M,hM,hbM⟩ := hb.exists_pos_norm_le
  let N := M + |R|
  let K : Set (Fin (n+r) → ℝ) := Icc (fun _ => -N) (fun _ => N)
  have hc : IsCompact ((WithLp.toLp 2 : (Fin (n+r) → ℝ) → X (n+r)) '' K) :=
    isCompact_Icc.image (PiLp.continuous_toLp 2 _)
  refine hc.isBounded.subset ?_
  intro x hx
  have hu (i : Fin (n+r)) : |x i| ≤ N := by
    refine Fin.addCases (motive := fun i => |x i| ≤ N) ?_ ?_ i
    · intro j
      let y : X n := WithLp.toLp 2 (fun a => x (Fin.castAdd r a))
      have h : ‖y j‖ ≤ M := (PiLp.norm_apply_le y j).trans (hbM _ hx.1)
      exact h.trans (le_add_of_nonneg_right (abs_nonneg _))
    · intro j
      rw [abs_of_pos (hx.2 j).1]
      exact (hx.2 j).2.le.trans ((le_abs_self _).trans (le_add_of_nonneg_left hM.le))
  exact ⟨WithLp.ofLp x,⟨fun i => (abs_le.mp (hu i)).1,fun i => (abs_le.mp (hu i)).2⟩,rfl⟩

theorem box_data (h : n+r = d) (ho : IsOpen B) (hb : IsBounded B) (hR : 0 < R) :
    IsOpen (boxIn h B R) ∧ IsBounded (boxIn h B R) ∧ vol (boxIn h B R) = R^r * vol B := by
  subst d
  exact ⟨box_open r ho R,box_bounded r hb R,(box_volume r ho hR).trans (mul_comm _ _)⟩

end Packing
