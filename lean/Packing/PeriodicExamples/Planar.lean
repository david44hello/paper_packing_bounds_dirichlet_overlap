-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Packing.Core
public import Packing.PeriodicExamples.Applications

@[expose] public noncomputable section
open MeasureTheory Bornology Filter Set Topology
open scoped Pointwise
namespace Packing.Periodic

open Boxes

/-- The horizontal line section of a planar base at a given height. -/
def row (B : Set (X 2)) (t : ℝ) : Set ℝ :=
  {s | WithLp.toLp 2 ![t,s] ∈ B}

/-- The planar interval theorem used for the one-dimensional free direction. -/
def IntervalEstimate : Prop :=
  ∀ B : Set (X 2), IsOpen B → IsBounded B → B.Nonempty →
    (∀ᵐ t, (row B t).OrdConnected) → ∀ E : ℝ, 0 < E → polyaAt B E

variable {v b : ℝ} {U : Set (X 3)} {A : Frame 2} {D : Sides 2 b}
  {F : X 3 ≃ₗᵢ[ℝ] X 3}

/-- The first coordinate records height. The two horizontal axes may be rotated freely. -/
def preservesHeight (A : Frame 2) (F : X 3 ≃ₗᵢ[ℝ] X 3) : Prop :=
  ∀ t y, F (coord A (t,y)) 0 = t

lemma mem_row (hF : preservesHeight A F) (t s : ℝ) :
    s ∈ row (projection 2 1 (F '' U)) t ↔
      ∃ y ∈ slice A U t, F (coord A (t,y)) 1 = s := by
  constructor
  · rintro ⟨_,⟨_,⟨x,hx,rfl⟩,rfl⟩,he⟩
    have h₀ : F x 0 = t := congrArg (fun z : X 2 => z 0) he
    have h₁ : F x 1 = s := congrArg (fun z : X 2 => z 1) he
    obtain ⟨⟨u,y⟩,rfl⟩ := (coord A).surjective x
    rw [hF] at h₀
    subst u
    exact ⟨y,hx,h₁⟩
  · rintro ⟨y,hy,hs⟩
    refine ⟨_,⟨_,⟨coord A (t,y),hy,rfl⟩,rfl⟩,?_⟩
    ext i
    fin_cases i
    · exact hF t y
    · exact hs

/-- Projecting the convex horizontal sections along a horizontal line gives intervals
or empty sets at almost every height. -/
theorem projected_rows (h : Layout U v A D) (hF : preservesHeight A F) :
    ∀ᵐ t, (row (projection 2 1 (F '' U)) t).OrdConnected := by
  filter_upwards [h.sections] with t ht
  apply Convex.ordConnected
  intro s hs u hu a b ha hb hab
  obtain ⟨y,hy,rfl⟩ := (mem_row hF t s).mp hs
  obtain ⟨z,hz,rfl⟩ := (mem_row hF t u).mp hu
  apply (mem_row hF _ _).mpr
  refine ⟨_,ht.1 hy hz ha hb hab,?_⟩
  have he : (t,a • y + b • z) = a • (t,y) + b • (t,z) := by
    ext
    · change t = a*t + b*t
      rw [← add_mul,hab,one_mul]
    · rfl
  rw [he,map_add,map_smul,map_smul,map_add,map_smul,map_smul]
  rfl

theorem planar_base (hi : IntervalEstimate) (h : Layout U v A D) (hF : preservesHeight A F) :
    ∀ E : ℝ, 0 < E → polyaAt (projection 2 1 (F '' U)) E :=
  hi _ (projection_open (F.toHomeomorph.isOpenMap _ h.op))
    (projection_bd (F.toContinuousLinearEquiv.toContinuousLinearMap.lipschitzWith.isBounded_image h.bd))
    (projection_ne (h.ne.image _)) (projected_rows h hF)

/-- In dimension three, the cited interval estimate supplies the required base inequality. -/
theorem planar_bound (hs : Stacks) (hi : IntervalEstimate) (v : ℝ) (hv : 0 < v) :
    ∃ c ε : ℝ, 0 < c ∧ 0 < ε ∧
      ∀ {U : Set (X 3)} {b : ℝ} {A : Frame 2} {D : Sides 2 b}
        {F : X 3 ≃ₗᵢ[ℝ] X 3} (e : Basis 1),
        Layout U v A D → preservesHeight A F →
        1-ε ≤ vol U / (covol e * vol (projection 2 1 (F '' U))) →
        fraction 2 (F '' U) e ≤ ε →
        ∀ k : ℝ, 0 < k →
          c * vol U * k^3 / (1+k*b) ≤ L 3 * vol U * k^3 - N U (k^2) := by
  obtain ⟨c,ε,hc,hε,H⟩ := projected_bound hs 2 le_rfl v hv
  refine ⟨c,ε,hc,hε,?_⟩
  intro U b A D F e h hF hρ hα
  exact H (n := 2) (r := 1) rfl le_rfl F.toIsometryEquiv e ⟨A,D,h⟩ hρ hα
    (fun _ => planar_base hi h hF)

end Packing.Periodic
