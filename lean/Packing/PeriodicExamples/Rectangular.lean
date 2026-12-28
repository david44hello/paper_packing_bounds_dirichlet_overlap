-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Packing.Core
public import Packing.PeriodicExamples.Counting
public import Packing.Boxes.Geometry

@[expose] public noncomputable section
open MeasureTheory Bornology Filter Set Topology
open scoped Pointwise
namespace Packing.Periodic

open Boxes
variable {m : ℕ} {b v : ℝ} {D : Sides m b} {A : Frame m} {U : Set (X (m+1))}

/-- The lattice basis consists of the edge vectors of the section box. -/
def edges (D : Sides m b) : Basis m :=
  (EuclideanSpace.basisFun (Fin m) ℝ).toBasis.unitsSMul
    (fun i => Units.mk0 (D.side i) (D.pos.trans_le (D.le i)).ne')

lemma edge_coord (D : Sides m b) (i j : Fin m) :
    edges D i j = if i = j then D.side i else 0 := by
  rw [edges,Module.Basis.unitsSMul_apply]
  change D.side i * (EuclideanSpace.basisFun (Fin m) ℝ i) j = _
  rw [EuclideanSpace.basisFun_apply]
  simp [PiLp.single_apply, eq_comm]

lemma repr_edge (D : Sides m b) (x : X m) (j : Fin m) :
    (edges D).repr x j * D.side j = x j := by
  have he := congrArg (EuclideanSpace.proj j) ((edges D).sum_repr x)
  rw [map_sum] at he
  change (∑ i, ((edges D).repr x i • edges D i) j) = x j at he
  simpa [PiLp.smul_apply,edge_coord] using he

lemma edge_domain (D : Sides m b) :
    ZSpan.fundamentalDomain (edges D) =
      WithLp.ofLp ⁻¹' (univ.pi (fun i => Ico (0 : ℝ) (D.side i))) := by
  ext x
  rw [ZSpan.mem_fundamentalDomain]
  simp only [mem_preimage, Set.mem_pi, mem_univ, forall_const, mem_Ico]
  refine forall_congr' fun i => ?_
  have hp := D.pos.trans_le (D.le i)
  have he := repr_edge D x i
  constructor
  · rintro ⟨h₁,h₂⟩
    exact ⟨by nlinarith, by nlinarith⟩
  · rintro ⟨h₁,h₂⟩
    exact ⟨by nlinarith, by nlinarith⟩

theorem edges_covol (D : Sides m b) : covol (edges D) = D.size := by
  have hm : MeasurableSet (univ.pi (fun i => Ico (0 : ℝ) (D.side i))) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Ico
  rw [covol_eq,edge_domain,vol,
    (PiLp.volume_preserving_ofLp (Fin m)).measure_preimage hm.nullMeasurableSet]
  simpa [Sides.size] using Real.volume_pi_Ico_toReal (a := fun _ : Fin m => (0 : ℝ))
    (b := D.side) (fun i => (D.pos.trans_le (D.le i)).le)

lemma edge_separation {z : lattice (edges D)} (hz : z ≠ 0) :
    ∃ i, D.side i ≤ |(z : X m) i| := by
  obtain ⟨a,ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp z.property
  have he (j : Fin m) : (a j : ℝ) * D.side j = (z : X m) j := by
    have hh := congrArg (EuclideanSpace.proj j) ha
    rw [map_sum] at hh
    change (∑ i, (a i • edges D i) j) = (z : X m) j at hh
    simpa [PiLp.smul_apply,edge_coord, zsmul_eq_mul] using hh
  obtain ⟨i,hi⟩ : ∃ i, a i ≠ 0 := by
    by_contra! hh
    exact hz (Subtype.ext (by rw [← ha]; simp [hh]))
  have hi' : 1 ≤ |(a i : ℝ)| := by
    have hpos : 0 < |a i| := abs_pos.mpr hi
    exact_mod_cast (show (1 : ℤ) ≤ |a i| by omega)
  refine ⟨i,?_⟩
  rw [← he, abs_mul, abs_of_pos (D.pos.trans_le (D.le i))]
  exact le_mul_of_one_le_left (D.pos.trans_le (D.le i)).le hi'

/-- Openness lets us test two points of one section at a common good height,
without choosing any measurable motion of the box. -/
lemma coord_diameter (h : Layout U v A D) {x : ℝ} {y z : X m}
    (hy : y ∈ slice A U x) (hz : z ∈ slice A U x) (i : Fin m) :
    |y i - z i| ≤ D.side i := by
  let S := {t | y ∈ slice A U t ∧ z ∈ slice A U t}
  have ho : IsOpen S := (h.op.preimage ((coord A).continuous.comp
    (continuous_id.prodMk continuous_const))).inter
      (h.op.preimage ((coord A).continuous.comp (continuous_id.prodMk continuous_const)))
  obtain ⟨t,⟨hy',hz'⟩,ht⟩ : ∃ t ∈ S, Fits D (slice A U t) := by
    by_contra! hh
    have hnull : volume S = 0 := by
      refine measure_mono_null ?_ (ae_iff.mp h.sections)
      intro t ht hgood
      exact hh t ht hgood.2
    exact (ho.measure_pos volume ⟨x,hy,hz⟩).ne' hnull
  obtain ⟨u,hu⟩ := ht
  exact abs_le.mpr ⟨by linarith [(hu y hy' i).1,(hu z hz' i).2],
    by linarith [(hu z hz' i).1,(hu y hy' i).2]⟩

/-- Even at exceptional heights no open section can meet its nontrivial edge translate. -/
theorem slice_separated (h : Layout U v A D) {x : ℝ} {y : X m}
    {z : lattice (edges D)} (hz : z ≠ 0) (hy : y ∈ slice A U x) :
    y - (z : X m) ∉ slice A U x := by
  intro hw
  obtain ⟨i,hi⟩ := edge_separation hz
  have hc : Continuous (fun t : ℝ => y + t • (z : X m)) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have he : ∀ᶠ t : ℝ in 𝓝[>] 0, y + t • (z : X m) ∈ slice A U x :=
    (hc.continuousWithinAt.tendsto.eventually
      ((slice_open h.op A x).eventually_mem (by simpa using hy)))
  obtain ⟨t,ht,ht'⟩ := (he.and self_mem_nhdsWithin).exists
  have htpos : 0 < t := ht'
  have hle := coord_diameter h ht hw i
  change |y i + t * (z : X m) i - (y i - (z : X m) i)| ≤ D.side i at hle
  rw [show y i + t * (z : X m) i - (y i - (z : X m) i) =
      (1+t) * (z : X m) i by ring, abs_mul, abs_of_pos (by positivity : 0 < 1+t)] at hle
  nlinarith [D.pos.trans_le (D.le i)]

end Packing.Periodic
