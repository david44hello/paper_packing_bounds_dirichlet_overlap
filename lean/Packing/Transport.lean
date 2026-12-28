-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Packing.Definitions
public import Packing.Final

/-!
The standalone statements use only Mathlib. The corresponding Dirichlet and
Gaussian quantities in the proof library agree by unfolding their definitions.
The lemmas below transport the named records field by field.
-/
@[expose] public section
namespace DrumPacking.Transport
variable {d n r m : ℕ} {g : ℝ → ℝ}

theorem config {U : Set (X d)} {B : Set (X n)} {ρ α : ℝ}
    (h : Config U B r ρ α) : Packing.Config U B r ρ α :=
  ⟨h.op,h.bd,h.ne,h.base_op,h.base_bd,h.base_ne,h.free,h.density,h.error,h.seq⟩

theorem stack {U : Set (X (m+1))} {v b : ℝ} (h : Boxes.Stack U v b) :
    Packing.Boxes.Stack U v b := by
  obtain ⟨A,D,H⟩ := h
  exact ⟨A,⟨D.side,D.pos,D.sorted,D.least⟩,H.op,H.bd,H.ne,H.sections,H.fills⟩

theorem phase (h : ∀ m : ℕ, 2 ≤ m →
    ∃ T : Boxes.Hemisphere m, Boxes.A2 T ∧ Boxes.StripLocalization T) :
    ∀ m : ℕ, 2 ≤ m → ∃ T : Packing.Boxes.Hemisphere m,
      Packing.Boxes.A2 T ∧ Packing.Boxes.StripLocalization T := by
  intro m hm
  obtain ⟨T,⟨p,hp,hp',hw⟩,hs⟩ := h m hm
  refine ⟨⟨T.T,T.nonneg,T.anti,T.exterior,T.empty⟩,⟨p,hp,hp',?_⟩,hs⟩
  intro w hw' τ hτ
  obtain ⟨F⟩ := hw w hw' τ hτ
  exact ⟨⟨F.ε,F.R,F.ρ,F.C,F.eps,F.radius,F.tolerance,F.pos,F.B,F.tr,F.phase,F.empty,
    F.nonneg,F.anti,F.rank,F.localize,F.trace,F.insert_low,F.insert_high⟩⟩

theorem kernel {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (s : ℝ) (x : E) :
    Gaussian.heatKernel s x = TauCeti.heatKernel s x :=
  (TauCeti.heatKernel_apply s x).symm

theorem fk (h : Extraction.StandardFK d g) : Packing.Extraction.StandardFK d g := by
  unfold Extraction.StandardFK at h
  simp only [kernel] at h
  exact h

theorem profile (h : Extraction.Profile g) : Packing.Extraction.Profile g := by
  have he : Extraction.gaussianCDF = Packing.Extraction.gaussianCDF := by
    funext x
    simp only [Extraction.gaussianCDF,Packing.Extraction.gaussianCDF,kernel]
  refine ⟨h.nonneg,h.anti,h.localLip,?_⟩
  rw [← he]
  exact h.halfspaces

theorem transfer (h : PhaseCosts.Realify.RealTransfer) :
    Packing.PhaseCosts.Realify.RealTransfer := by
  intro ι _ _ E _ _ _ R s n hs hn hr Z B U hb hu hz α hα
  exact h ι E R s n hs hn hr ⟨Z.z,Z.dz,Z.deriv,Z.cont,Z.left,Z.right⟩ B U hb hu hz α hα

theorem enclosed {F S : Set (X d)} (h : Stability.Enclosed F S) :
    Packing.Stability.Enclosed F S :=
  ⟨h.inner,h.outer,h.bounded,h.sub,h.positive⟩

theorem stability (h : Packing.Stability.Bound d) : Stability.Bound d := by
  obtain ⟨⟨c,hc,h⟩,he⟩ := h
  refine ⟨⟨c,hc,?_⟩,?_⟩
  · intro M hM
    obtain ⟨C,hC,hg,hq⟩ := h M hM
    refine ⟨C,hC,?_,?_⟩
    · intro F S hfs U hu
      exact hg (enclosed hfs) hu
    · intro F S hfs hs U hu
      exact hq (enclosed hfs) hs hu
  · intro F S hs hl
    exact he F S (fun n => enclosed (hs n)) hl

end DrumPacking.Transport
