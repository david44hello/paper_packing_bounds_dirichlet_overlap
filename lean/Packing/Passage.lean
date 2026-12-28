-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Packing.Approximation

@[expose] public noncomputable section
open MeasureTheory Bornology Filter Set Topology
open scoped Function
namespace Packing

namespace Retained
variable {d n : ℕ} {U : Set (X d)} {B : Set (X n)}
variable {ρ k ζ q α D b c C a H A : ℝ}

theorem base_nonneg (B : Set (X n)) (hq : 0 < q) : 0 ≤ baseDeficit B q := by
  unfold baseDeficit
  split
  · exact le_rfl
  apply div_nonneg _ ENNReal.toReal_nonneg
  refine le_csInf ⟨_,0,(HeatDomain.testFunctions B).zero_mem,rfl⟩ ?_
  rintro _ ⟨v,_,rfl⟩
  exact HeatDomain.cost_nonneg B (by positivity) v

theorem pass {M T Z : ℝ} {x : ℕ → ℝ} (ht : Tendsto x atTop (𝓝 ρ)) (hD : 0 ≤ D)
    (h0 : n=0 → D=0) (hζ : 0 < ζ)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, Approx d b c C a H A D M T Z α ζ ε ρ
      (x j) (ratio U k (x j))) :
    ∃ Y, Balance.AtFrequency d n b c C a H A (ratio U k ρ) M T Z α ζ D Y := by
  let f (r : ℝ) := (ratio U k r - A*ζ⁻¹*α^(1/(d:ℝ))) / (1+ζ)^d
  have hlim : Tendsto (fun j => f (x j)) atTop (𝓝 (f ρ)) :=
    ((((ht.mul_const _).div_const _).sub_const _).div_const _)
  have hδ : Tendsto (fun j => |x j - ρ|) atTop (𝓝 0) := by
    simpa using (ht.sub_const ρ).abs
  have he : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hp : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  refine ⟨f ρ,hD,h0,?_,?_,?_,?_⟩
  · have H := he.const_add (1-b*D)
    rw [add_zero] at H
    refine ge_of_tendsto H ?_
    filter_upwards [hp] with ε hε
    exact le_of_tendsto hlim ((h ε hε).mono fun _ hj => hj.inc)
  · intro t ht ht'
    let w := C*t*testCharge d t M T
    have H := (((he.const_add D).const_mul (C*slow d t)).const_add (1-c*t)).add_const w
    rw [add_zero] at H
    refine ge_of_tendsto H ?_
    filter_upwards [hp] with ε hε
    exact le_of_tendsto hlim ((h ε hε).mono fun _ hj => hj.field t ht ht')
  · have hfinal := ((he.const_add (D+α)).const_mul H).const_add (1-a*heatGain d Z)
    rw [add_zero] at hfinal
    refine ge_of_tendsto hfinal ?_
    filter_upwards [hp] with ε hε
    have hh := ((hδ.const_add (D+α+ε)).const_mul H).const_add (1-a*heatGain d Z)
    rw [add_zero] at hh
    exact le_of_tendsto_of_tendsto hlim hh ((h ε hε).mono fun _ hj => hj.heat)
  · exact le_of_eq (by unfold f; rw [mul_div_cancel₀ _ (pow_pos (by positivity : 0 < 1+ζ) d).ne',
      sub_add_cancel])

theorem product_density_limit {r : ℕ} (h : n+r=d)
    (ho : IsOpen B) (hb : IsBounded B) {R : ℕ → ℝ} {m : ℕ → ℕ}
    (hR : ∀ j, 0 < R j)
    (hlim : Tendsto (fun j => (m j : ℝ)*vol U / (R j ^ r * vol B)) atTop (𝓝 ρ)) :
    Tendsto (fun j => fraction (m j) U (boxIn h B (R j))) atTop (𝓝 ρ) := by
  refine hlim.congr' (Eventually.of_forall fun j => ?_)
  simp only [fraction, (box_data h ho hb (hR j)).2.2]

end Retained
end Packing
