-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Combine the counted spaces and restore dimensions after the free and Taylor constraints.
module
public import Packing.Core
public import Packing.LowerTrials.Copy
public import Packing.LowerTrials.Construct
public import Packing.LowerTrials.Synthesis
public import Packing.Filler.Localization

@[expose] public noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace Packing.LowerTrials
open Filler
variable {d n K J a : ℕ} {R t γ b A C : ℝ} {Z : Cell d}

variable {U V : Set (X d)} {E : ℝ} {W : Density d A}

def kinetic (R : ℝ) (u : Coeff d) (e : ℝ) :=
  HasSum (fun p => ‖frequency R p‖ ^ 2 * ‖u p‖ ^ 2) e

/-- The two properties used of a Dirichlet form closure on a fixed cube. -/
def Attainment (d : ℕ) : Prop :=
  ∀ {R A E : ℝ} {W : Density d A} {U : Set (X d)} {m : ℕ}, 0 ≤ A →
    ∀ hR : 0 < R, IsOpen U → U ⊆ cube d R → smooth U W E m →
      ∃ T : (Fin m → ℂ) →ₗ[ℂ] Coeff d, Function.Injective T ∧
        ∀ y, Dirichlet R U (T y) ∧ ∃ e, kinetic R (T y) e ∧
          e ≤ E * ‖T y‖ ^ 2 + cost W hR (T y)

def Locality (d : ℕ) : Prop :=
  ∀ {R A : ℝ} {W : Density d A} {U V : Set (X d)} {u v : Coeff d} {e k : ℝ},
    ∀ hR : 0 < R, U ⊆ cube d R → V ⊆ cube d R → Disjoint U V →
    Function.support W.val ⊆ U → Dirichlet R U u → Dirichlet R V v →
    kinetic R u e → kinetic R v k →
      ⟪u,v⟫_ℂ = 0 ∧ kinetic R (u+v) (e+k) ∧ cost W hR v = 0 ∧
      cost W hR (u+v) = cost W hR u

theorem join (hatt : Attainment d) (hloc : Locality d) (hA : 0 ≤ A)
    (hR : 0 < R) (hu : IsOpen U) (hv : IsOpen V) (hu' : U ⊆ cube d R)
    (hv' : V ⊆ cube d R) (hd : Disjoint U V) (hs : Function.support W.val ⊆ U)
    (hf : smooth U W 1 n) (hh : smooth V W (cutoff γ t) J) :
    ∃ T : (Fin (n+J) → ℂ) →ₗ[ℂ] Coeff d, Function.Injective T ∧
      ∀ y, ∃ f, Dirichlet R U f ∧ Dirichlet R V (T y-f) ∧
        Forms R γ t (T y) f (cost W hR (T y)) := by
  obtain ⟨B,hB,hb⟩ := hatt hA hR hu hu' hf
  obtain ⟨G,hG,hg⟩ := hatt hA hR hv hv' hh
  have hdim : Module.finrank ℂ ((Fin n → ℂ) × (Fin J → ℂ)) = n+J := by
    simp [Module.finrank_prod]
  let e := LinearEquiv.ofFinrankEq (R := ℂ) (Fin (n+J) → ℂ) ((Fin n → ℂ) × (Fin J → ℂ))
    (show Module.finrank ℂ (Fin (n+J) → ℂ) =
      Module.finrank ℂ ((Fin n → ℂ) × (Fin J → ℂ)) by rw [hdim]; simp)
  let T := (B.coprod G).comp e.toLinearMap
  have orth (x y) : ⟪B x,G y⟫_ℂ = 0 := by
    obtain ⟨h1,_,h2,_⟩ := hb x
    obtain ⟨h3,_,h4,_⟩ := hg y
    exact (hloc hR hu' hv' hd hs h1 h3 h2 h4).1
  refine ⟨T, (injective_iff_map_eq_zero _).mpr ?_, ?_⟩
  · intro y hy
    change B (e y).1 + G (e y).2 = 0 at hy
    have heq := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ (orth (e y).1 (e y).2)
    rw [hy,norm_zero] at heq
    have h1 : B (e y).1 = 0 := norm_eq_zero.mp
      (by nlinarith [sq_nonneg ‖G (e y).2‖])
    have h2 : G (e y).2 = 0 := by simpa [h1] using hy
    apply e.injective
    rw [map_zero]
    exact Prod.ext (hB (h1.trans (map_zero B).symm)) (hG (h2.trans (map_zero G).symm))
  intro y
  change ∃ f, Dirichlet R U f ∧ Dirichlet R V (B (e y).1 + G (e y).2 - f) ∧ _
  refine ⟨B (e y).1, (hb _).1, ?_, ?_⟩
  · rw [add_sub_cancel_left]
    exact (hg _).1
  obtain ⟨h1,ef,h2,hf'⟩ := hb (e y).1
  obtain ⟨h3,eh,h4,hh'⟩ := hg (e y).2
  obtain ⟨hp,he,ho,hc⟩ := hloc hR hu' hv' hd hs h1 h3 h2 h4
  change Forms R γ t (B (e y).1 + G (e y).2) (B (e y).1)
    (cost W hR (B (e y).1 + G (e y).2))
  refine ⟨by rw [inner_add_right,hp,add_zero], ef,eh,h2,?_,he,?_,?_⟩
  · rw [add_sub_cancel_left]; exact h4
  · simpa [hc] using hf'
  · rw [add_sub_cancel_left]; simpa [ho] using hh'

theorem direct (hd : 1 ≤ d) (hatt : Attainment d) (hloc : Locality d)
    (hR : 0 < R) (hA : 0 ≤ A) {P : Places Z R n} (hW : RepeatedPotential P W)
    (hZ : Z.Valid A b) (hb : 1 ≤ b) (γ t : ℝ) :
    Nonempty (Direct P W γ t) := by
  have hv : Stability.Potential Z.U Z.W A :=
    ⟨hZ.measurable,hZ.potential.mono fun _ h => ⟨h.1,h.2.trans (div_le_self hA (by nlinarith))⟩⟩
  have h1 := smooth_copies P hZ.inner hZ.op (fun i => counted_smooth hd hZ.op
    (hZ.bounded.subset hZ.inner) hA hv 1 W (P.move i) (hW.restrict i))
  have h2 := smooth_copies P hZ.sub hZ.outer (fun i => counted_smooth hd hZ.outer
    (hZ.bounded.subset hZ.sub) hA (Stability.Potential.zero Z.G hA)
    (cutoff γ t) W (P.move i) (by
      filter_upwards [ae_restrict_mem hZ.outer.measurableSet] with x hx
      exact Function.notMem_support.mp fun h =>
        disjoint_left.mp (separate P hZ.toLocal) (hW.support h)
          (mem_iUnion.mpr ⟨i,mem_image_of_mem _ hx⟩)))
  have hup : IsOpen (P.set Z.U) :=
    isOpen_iUnion fun i => (P.move i).toHomeomorph.isOpenMap _ hZ.op
  have hgp : IsOpen (P.set Z.G) :=
    isOpen_iUnion fun i => (P.move i).toHomeomorph.isOpenMap _ hZ.outer
  obtain ⟨T,hT,ht⟩ := join hatt hloc hA hR hup hgp (within P hZ.inner) (within P hZ.sub)
    (separate P hZ.toLocal) hW.support h1 h2
  refine ⟨⟨_,?_,T,hT,?_⟩⟩
  · simp only [Nat.cast_add,Nat.cast_mul,Stability.counted_ncard,Stability.potentialCount_zero,
      totalCount,mul_add]
  intro y
  obtain ⟨f,hf,hh,hform⟩ := ht y
  exact ⟨f, synthL d hR (T y), _,hf,hh,hform,
    residual (hW.support.trans (within P hZ.inner)) hR _⟩

theorem repetition_of (hd : 1 ≤ d) (hA : 0 ≤ A)
    (hatt : Attainment d) (hloc : Locality d) :
    Repetition d Stability.potentialCount A := by
  intro γ hg _
  let C := 64*A+1
  have hc : 1 ≤ C := by unfold C; linarith
  refine ⟨C,sideFactor d,by linarith,by unfold sideFactor; linarith [Real.sqrt_nonneg d],?_⟩
  intro K hK hb hk V hV hp Z hz t ht ht' R₀
  obtain ⟨R,hR₀,hR,n,hn,hscale,⟨P⟩⟩ := layout hz.toLocal R₀
  obtain ⟨W,hW,hm,c,z,ha⟩ := potential P hz hA hb
  obtain ⟨D⟩ := direct hd hatt hloc hR hA hW hz hb γ t
  obtain ⟨T,hT⟩ := construct hd hR hn hscale hA (by unfold C; linarith) hc hg ht ht'
    hK hk hm ha V hp D
  exact ⟨T,hT.symm ▸ hR₀⟩

end Packing.LowerTrials
