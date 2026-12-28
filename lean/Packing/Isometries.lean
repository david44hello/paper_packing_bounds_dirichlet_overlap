-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Packing.Cubes

@[expose] public noncomputable section
open MeasureTheory Bornology Filter Set Topology
open scoped Function
namespace Packing

variable {d m : ℕ} {U S : Set (X d)} {P : Fin m → Set (X d)}

lemma motion_preserves (f : X d ≃ᵢ X d) : MeasurePreserving f volume volume := by
  have h := (measurePreserving_add_right volume (f 0)).comp f.toRealLinearIsometryEquiv.measurePreserving
  have he : (fun x => x + f 0) ∘ f.toRealLinearIsometryEquiv = f := by
    ext x : 1
    simp [IsometryEquiv.toRealLinearIsometryEquiv_apply]
  rw [he] at h
  exact h

private theorem in_motion (f : X d ≃ᵢ X d) {x : X d} : f x ∈ f '' U ↔ x ∈ U := by
  constructor
  · rintro ⟨y,hy,h⟩
    exact (f.injective h) ▸ hy
  · exact fun hx => mem_image_of_mem f hx

theorem motion_vol (f : X d ≃ᵢ X d) (ho : IsOpen U) : vol (f '' U) = vol U := by
  have he : f '' U = f.symm ⁻¹' U := by
    ext x
    obtain ⟨y,rfl⟩ := f.surjective x
    rw [mem_preimage, f.symm_apply_apply, in_motion]
  rw [vol,he,(motion_preserves f.symm).measure_preimage ho.measurableSet.nullMeasurableSet]
  rfl

theorem motion_chord (f : X d ≃ᵢ X d) (ho : IsOpen U) (e : X d) :
    chord (f '' U) (f.toRealLinearIsometryEquiv e) = chord U e := by
  have h (x : X d) : chordLength (f '' U) (f.toRealLinearIsometryEquiv e) (f x) =
      chordLength U e x := by
    have hs : {s : ℝ | f x + s • f.toRealLinearIsometryEquiv e ∈ f '' U} =
        {s : ℝ | x + s • e ∈ U} := by
      ext s
      have he : f x + s • f.toRealLinearIsometryEquiv e = f (x + s • e) := by
        have ha := f.toRealLinearIsometryEquiv.map_add x (s • e)
        rw [map_smul, IsometryEquiv.toRealLinearIsometryEquiv_apply,
          IsometryEquiv.toRealLinearIsometryEquiv_apply] at ha
        have hb := congrArg (fun y => y + f 0) ha
        simp only [sub_add_cancel] at hb
        rw [hb]
        abel
      simp only [mem_ofPred_eq, he, in_motion]
    rw [chordLength,hs]
    rfl
  have hfo : IsOpen (f '' U) := f.toHomeomorph.isOpenMap U ho
  rw [chord,chord,← integral_indicator hfo.measurableSet,
    ← integral_indicator ho.measurableSet]
  rw [← (motion_preserves f).integral_comp f.toHomeomorph.measurableEmbedding]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ U
  · rw [indicator_of_mem (mem_image_of_mem f hx), indicator_of_mem hx, h]
  · rw [indicator_of_notMem (mt (in_motion f).mp hx),
      indicator_of_notMem hx]

theorem copies.opens (h : copies U S P) (ho : IsOpen U) (i : Fin m) : IsOpen (P i) := by
  obtain ⟨f,hf⟩ := (h i).2
  rw [hf]
  exact f.toHomeomorph.isOpenMap _ ho

theorem copies.total (h : copies U S P) (ho : IsOpen U) : totVol P = (m : ℝ)*vol U := by
  have hh (i) : vol (P i) = vol U := by
    obtain ⟨f,hf⟩ := (h i).2
    rw [hf,motion_vol f ho]
  simp [totVol,hh]

theorem copies.bound (h : copies U S P) (ho : IsOpen U) (hb : IsBounded S)
    (hp : Pairwise (Disjoint on P)) : (m : ℝ) * vol U ≤ vol S := by
  rw [← h.total ho]
  have hsub : ⋃ i, P i ⊆ S := iUnion_subset fun i => (h i).1
  have hfin : volume (⋃ i, P i) ≠ ⊤ := (hb.subset hsub).measure_lt_top.ne
  have he := measureReal_iUnion_fintype (μ := volume) hp (fun i => (h.opens ho i).measurableSet)
    (fun i => (hb.subset (h i).1).measure_lt_top.ne)
  exact he.symm.trans_le (measureReal_mono hsub hb.measure_lt_top.ne)

end Packing
