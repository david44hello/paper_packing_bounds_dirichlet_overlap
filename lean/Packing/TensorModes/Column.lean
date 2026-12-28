-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.20 - Compute the differentiated columns by cancelling the common phase of the two product modes.
module
public import Packing.Core
public import Packing.TensorModes.Operator

@[expose] public noncomputable section
open MeasureTheory Set Filter
open scoped InnerProductSpace ComplexConjugate Topology ContDiff ENNReal
namespace Packing.TensorModes
open Packing.Product
variable {n r : ℕ}

attribute [local instance] torVol torProb

variable (P : Drum n r)

theorem rate_difference (θ : Torus r) (a b : Mode r) (j : Fin r) :
    rate P θ b j - rate P θ a j =
      -(P.k : ℂ) * Complex.I * (P.freq (a.2 - b.2) j : ℂ) := by
  simp only [rate,Drum.momentum,Drum.freq,WithLp.ofLp_toLp,Pi.sub_apply]
  push_cast
  ring

theorem carrier_product (θ : Torus r) (a b : Mode r) (x : X n) (y : Fin r → ℝ) :
    conj (carrier P θ a.2 (P.pull x y)) * carrier P θ b.2 (P.pull x y) =
      UnitAddTorus.mFourier (-(a.2 - b.2)) (fun j => y j) := by
  rw [carrier_pull P θ a.2,carrier_pull P θ b.2, map_mul, neg_sub,sub_eq_add_neg,UnitAddTorus.mFourier_add,
    UnitAddTorus.mFourier_neg]
  have h := conj_unit _ (carrier_norm P θ 0 (P.pull x y))
  conv_rhs => rw [← one_mul (_ * _),← h]
  ring

theorem plane_product (θ : Torus r) (a b : Mode r) :
    ∀ᵐ x ∂volume.restrict P.base, ∀ y : Fin r → ℝ,
      conj (plane P θ a (P.pull x y)) * plane P θ b (P.pull x y) =
        (P.jac : ℂ) * conj (P.phi a.1 x) * P.phi b.1 x *
        UnitAddTorus.mFourier (-(a.2 - b.2)) (fun j => y j) := by
  filter_upwards [envelope_ae P a.1, envelope_ae P b.1] with x ha hb
  intro y
  rw [plane,plane,head_pull,ha,hb,← carrier_product P θ a b x y,← amp_sq,
    Complex.ofReal_pow,map_mul,map_mul,Complex.conj_ofReal]
  ring

theorem action_jet (θ : Torus r) (a b : Mode r) :
    ∀ᵐ z ∂volume.restrict (rect P), ∀ j,
      action P θ a (jet P θ b) j z =
        conj (plane P θ a z) * plane P θ b z * (rate P θ b j - rate P θ a j) := by
  apply ae_all_iff.mpr
  intro j
  filter_upwards [action_ae P θ a (jet P θ b) j,basis_ae P θ b,
    Lp.coeFn_smul (rate P θ b j) (basis P θ b)] with z hz hb hs
  rw [hz]
  change conj (plane P θ a z) * ((rate P θ b j • basis P θ b : H P) z -
    rate P θ a j * basis P θ b z) = _
  rw [hs,Pi.smul_apply,smul_eq_mul,hb]
  ring

def column (θ : Torus r) (a b : Mode r) :=
  pair P (action P θ a (jet P θ b))

theorem shape (θ : Torus r) (a b : Mode r) :
    Column P.phi (labelOf a b) (column P θ a b) := by
  have h := pair_ae P (action P θ a (jet P θ b))
  have h' := (ae_restrict_iff' P.hF.measurableSet).mp h
  have hp := pull_ae P (ae_restrict_of_ae (s := rect P) h')
  filter_upwards [hp,pull_ae P (action_jet P θ a b),plane_product P θ a b,
    P.phi_ae a.1,P.phi_ae b.1] with x hx hj hg ha hb
  filter_upwards [hx,hj] with y hy hh
  intro hz j
  rw [column, hy hz j, hh j,hg, rate_difference]
  simp only [Field.modeFactor,labelOf,ha,hb,Complex.conj_ofReal]
  ring

end Packing.TensorModes
