-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Pass support separation and the potential identity to the Dirichlet closure.
module
public import Packing.Core
public import Packing.LowerTrials.TestSpace

@[expose] public noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace Packing.LowerTrials
open Filler
variable {d n K J a : ℕ} {R t γ b A C : ℝ} {Z : Cell d}

variable {U V : Set (X d)} {u v : Coeff d} {e : ℝ} {W : Density d A}

theorem lift_closed (hR : 0 < R) (hs : U ⊆ cube d R)
    (hu : Dirichlet R U u) (he : kinetic R u e) :
    ∃ w : Coeff d, down R w = u ∧ w ∈ closure {v | Test R U v} := by
  have hsum : Summable (fun p => (1+‖frequency R p‖ ^ 2) * ‖u p‖ ^ 2) :=
    ((parseval u).summable.add he.summable).congr fun p => by rw [add_mul,one_mul]
  obtain ⟨w,hw⟩ := weighted_exists R hsum
  refine ⟨w,lp.ext (funext hw),Metric.mem_closure_iff.mpr fun ε hε => ?_⟩
  obtain ⟨a,ha,b,hb,herr⟩ := hu _ (sq_pos_of_pos (half_pos hε))
  obtain ⟨z,hz⟩ := weighted_exists R
    (coeff_total hR hs (⟨a,ha⟩ : HeatDomain.testFunctions U) ⟨b,hb⟩).summable
  refine ⟨z, ⟨a,ha,b,hb,hz⟩, ?_⟩
  have ht : ‖w-z‖ ^ 2 ≤ (ε/2)^2 := by
    apply le_of_tendsto (parseval (w-z))
    filter_upwards with s
    refine (Finset.sum_le_sum ?_).trans (herr s)
    intro p _
    rw [← up_sq R (w-z),map_sub,FunLike.coe_sub,Pi.sub_apply,hw,hz]
  rw [dist_eq_norm]
  exact (le_of_sq_le_sq ht (half_pos hε).le).trans_lt (half_lt_self hε)

theorem closed_pair (hR : 0 < R) (hU : U ⊆ cube d R) (hV : V ⊆ cube d R)
    (hd : Disjoint U V) (hu : u ∈ closure {w | Test R U w}) (hv : v ∈ closure {w | Test R V w}) :
    ⟪down R u, down R v⟫_ℂ = 0 ∧ ‖u+v‖^2 = ‖u‖^2 + ‖v‖^2 := by
  let P := {z : Coeff d × Coeff d |
    ⟪down R z.1, down R z.2⟫_ℂ = 0 ∧ ‖z.1+z.2‖^2 = ‖z.1‖^2 + ‖z.2‖^2}
  have hp : IsClosed P :=
    (isClosed_eq (((down_cont R).comp continuous_fst).inner ((down_cont R).comp continuous_snd))
      continuous_const).inter (isClosed_eq (by fun_prop) (by fun_prop))
  have hsub : {w | Test R U w} ×ˢ {w | Test R V w} ⊆ P :=
    fun _ h => core_pair hR hU hV hd h.1 h.2
  have hh := closure_minimal hsub hp
  rw [closure_prod_eq] at hh
  exact @hh (u,v) ⟨hu,hv⟩

theorem cost_zero (hR : 0 < R) (hV : V ⊆ cube d R)
    (hd : Disjoint U V) (hs : Function.support W.val ⊆ U) (hv : v ∈ closure {w | Test R V w}) :
    cost W hR (down R v) = 0 := by
  have he : IsClosed {w : Coeff d | cost W hR (down R w) = 0} :=
    isClosed_eq ((cost_continuous W hR).comp (down_cont R)) continuous_const
  refine closure_minimal ?_ he hv
  intro w hw
  obtain ⟨a,b,h⟩ := (test_iff hR hV).mp hw
  change (∫ x, ‖W.apply (synthL d hR (down R w)) x‖ ^ 2) = 0
  apply integral_eq_zero_of_ae
  filter_upwards [h] with x hx
  by_cases h0 : W.val x = 0
  · simp [Density.apply,h0]
  have hz : RepeatedTrials.testC a b x = 0 := Function.notMem_support.mp
    fun h' => disjoint_left.mp hd (hs h0) (RepeatedTrials.testC_sup a b h')
  simp [Density.apply,hx,hz]

theorem locality (d : ℕ) : Locality d := by
  intro R A W U V u v e k hR hU hV hd hs hu hv he hk
  obtain ⟨f,rfl,hf⟩ := lift_closed hR hU hu he
  obtain ⟨g,rfl,hg⟩ := lift_closed hR hV hv hk
  have hz := cost_zero hR hV hd hs hg
  obtain ⟨h1,h2⟩ := closed_pair hR hU hV hd hf hg
  refine ⟨h1,?_,hz,?_⟩
  · have hh := graph_energy R (f+g)
    have hm := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h1
    simp only [← sq] at hm
    rw [map_add,h2,hm] at hh
    have he' := he.unique (graph_energy R f)
    have hk' := hk.unique (graph_energy R g)
    rw [show ‖f‖ ^ 2 + ‖g‖ ^ 2 - (‖down R f‖ ^ 2 + ‖down R g‖ ^ 2) = e+k by linarith] at hh
    exact hh
  · unfold cost at hz ⊢
    rw [← mult_norm] at hz
    have hzero := norm_eq_zero.mp (sq_eq_zero_iff.mp hz)
    rw [← mult_norm,← mult_norm,map_add,map_add,hzero,add_zero]

end Packing.LowerTrials
