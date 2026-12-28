-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Packing.Core
public import Packing.PhaseCosts.Outer
public import Packing.PhaseCosts.Traces

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
namespace Packing.PhaseCosts
open Classical Stability Stability.Radial Stability.Fourier Stability.Diagonal
variable {d : ℕ} {R τ M l : ℝ} {κ : Cutoffs} {f U : X d → ℝ}

abbrev Coeff (d : ℕ) := Stability.Lattice (d+1) → ℂ

def atZero (S : Finset (Stability.Lattice d)) (T : Finset (Stability.Lattice (d+1))) :
    Coeff d →ₗ[ℂ] (S → ℂ) :=
  LinearMap.pi fun i => ∑ p ∈ T.filter (fun p => tailMode p = i.val), LinearMap.proj p

def inside (κ : Cutoffs) (R l : ℝ) (f U : X (d+1) → ℝ)
    (T : Finset (Stability.Lattice (d+1))) (x : Coeff d) :=
  form T (dispersion R) x + l * perturbation κ R f (embed T x) -
    4 * potentialForm R U (embed T x)

def cutBudget (D : Disk d R τ) (κ : Cutoffs) (l : ℝ) (f U : X (d+1) → ℝ) :=
  R * (∑ i : D.S, D.b i) - l * ((∑ i : D.S, D.p κ i ^ 2) * (R * Stability.average R f) / 2) +
    4 * l * ((∑ i : D.S, D.p κ i ^ 2) * variation κ * (R * Stability.average R f)) +
    8 * (∑ i : D.S, (D.b i)⁻¹) * (R * Stability.average R U)

/-- The remaining fixed-cell estimate after the output projection and the axial cut. -/
def CutEstimate (d : ℕ) (κ : Cutoffs) : Prop :=
  ∀ {R τ M l : ℝ}, 1 ≤ R → R⁻¹ ≤ τ → τ < 1/4 → 0 < M → l ∈ Ioo (0:ℝ) (1/8) →
  ∀ (D : Disk d R τ) (T : Finset (Stability.Lattice (d+1))),
    (∀ p ∈ T, tailMode p ∈ D.S) →
  ∀ f U : X (d+1) → ℝ, Potential (cube (d+1) R) f 1 → Potential (cube (d+1) R) U M →
  ∀ (E : Type) [AddCommGroup E] [Module ℂ E] [Module.Finite ℂ E] (x : E →ₗ[ℂ] Coeff d),
    (∀ v, atZero D.S T (x v) = 0) →
    (∀ v, v ≠ 0 → inside κ R l f U T (x v) < 0) →
    Real.pi * Module.finrank ℂ E ≤ cutBudget D κ l f U

section
variable {f U : X (d+1) → ℝ}

theorem compressed (D : Disk d R τ) (hr : 1 ≤ R) (hτ : R⁻¹ ≤ τ) (ht : τ < 1/4)
    (hM : 0 < M) (hu : Potential (cube (d+1) R) U M) (κ : Cutoffs) (l : ℝ)
    (f : X (d+1) → ℝ) (T : Finset (Stability.Lattice (d+1))) :
    ∃ J : Finset (Stability.Lattice (d+1)), (∀ p ∈ J, tailMode p ∈ D.S) ∧
    ∃ m : ℕ, (m:ℝ) ≤ (bandCost (d+1) * τ + 8 * outerConstant d M * Stability.average R U) *
      R^(d+1) ∧ ∃ cut : Coeff d →ₗ[ℂ] Block m, ∀ x, cut x = 0 →
      inside κ R l f U J x ≤ fullForm κ R l f U (embed T x) := by
  let P := fun p : Stability.Lattice (d+1) => tailMode p ∈ D.S
  let J := T.filter P
  let I := T.filter (fun p => ¬ P p)
  have hi (p) (h : p ∈ I) : 1 - τ ≤ ‖wave R (tailMode p)‖^2 :=
    le_of_not_gt (mt (D.mem _).mpr (Finset.mem_filter.mp h).2)
  obtain ⟨m,hm,c,hc⟩ := outer_constraints hr hτ ht hM hu I hi
  refine ⟨J,fun _ h => (Finset.mem_filter.mp h).2,m,hm,c,?_⟩
  intro x hx
  have hp : perturbation κ R f (embed T x) = perturbation κ R f (embed J x) := by
    have he (y : X (d+1)) :
        poly R (fun v => κ.P (‖transverse v‖^2)) (embed T x) y =
        poly R (fun v => κ.P (‖transverse v‖^2)) (embed J x) y := by
      rw [GramFactor.poly_embed,GramFactor.poly_embed]
      symm
      apply Finset.sum_subset (Finset.filter_subset P T)
      intro p h hn
      have h' := hi p (Finset.mem_filter.mpr ⟨h,fun h' => hn (Finset.mem_filter.mpr ⟨h,h'⟩)⟩)
      rw [transverse_sq,κ.far _ (by linarith)]
      simp
    unfold perturbation
    simp_rw [he]
  have hf : freeForm R (embed T x) = form J (dispersion R) x + form I (dispersion R) x :=
    (diagonal_form (dispersion R) x).trans (form_partition T P x _)
  have hpot := potential_add (zero_lt_one.trans_le hr) hu (embed J x) (embed I x)
  have he : embed T x = embed J x + embed I x := embed_partition T P x
  rw [← he] at hpot
  rw [inside,fullForm,hp,hf]
  linarith only [hpot,hc x hx]

theorem split_index (hcut : CutEstimate d κ)
    (D : Disk d R τ) (hr : 1 ≤ R) (hτ : R⁻¹ ≤ τ) (ht : τ < 1/4)
    (hM : 0 < M) (hl : l ∈ Ioo (0:ℝ) (1/8))
    (hf : Potential (cube (d+1) R) f 1) (hu : Potential (cube (d+1) R) U M)
    {V : Submodule ℂ (Modes (d+1))} (hv : Negative (fullForm κ R l f U) V) :
    ∃ i j : ℕ, Module.finrank ℂ V ≤ i + j ∧
      Real.pi * i ≤ cutBudget D κ l f U + Real.pi * D.S.card ∧
      (j:ℝ) ≤ (bandCost (d+1) * τ + 8 * outerConstant d M * Stability.average R U) * R^(d+1) := by
  let inst := hv.1
  obtain ⟨T,hT,_⟩ := Stability.Fourier.select (R := R) (b := 0) hv.1
    (fun _ _ _ _ => abs_nonneg _)
  let read : V →ₗ[ℂ] Coeff d := LinearMap.pi fun i =>
    (FunLike.evalLinearMap ℂ (Modes (d+1)) i).comp V.subtype
  have he (v : V) : embed T (read v) = v.val := by
    ext i
    by_cases h : i ∈ T
    · exact embed_at _ h
    · exact (Finsupp.notMem_support_iff.mp (fun h' => h (support_le (read v) h'))).trans
        (Finsupp.notMem_support_iff.mp (fun h' => h (hT v v.property h'))).symm
  obtain ⟨J,hJ,m,hm,c,hc⟩ := compressed D hr hτ ht hM hu κ l f T
  let K := (c.prod (atZero D.S J)).comp read
  let E := LinearMap.ker K
  let instV : AddCommGroup V := inferInstance
  let instE : AddCommGroup E := by unfold E; infer_instance
  let x := read.domRestrict E
  have hz (v : E) : atZero D.S J (x v) = 0 := congrArg Prod.snd (show K v = 0 from v.property)
  have hn (v : E) (hne : v ≠ 0) : inside κ R l f U J (x v) < 0 := by
    have h := hc (x v) (congrArg Prod.fst (show K v = 0 from v.property))
    change _ ≤ fullForm κ R l f U (embed T (read v.val)) at h
    rw [he] at h
    exact h.trans_lt (hv.2 _ v.val.property (fun h' => hne (Subtype.ext (Subtype.ext h'))))
  have hb := hcut hr hτ ht hM hl D J hJ f U hf hu E x hz hn
  refine ⟨Module.finrank ℂ E + D.S.card,m,?_,?_,hm⟩
  · have heq : Module.finrank ℂ (LinearMap.range K) + Module.finrank ℂ E =
        Module.finrank ℂ V := K.finrank_range_add_finrank_ker
    have hle : Module.finrank ℂ (LinearMap.range K) ≤ m + D.S.card := by
      simpa [Block,Module.finrank_prod] using (LinearMap.range K).finrank_le
    omega
  · rw [Nat.cast_add,mul_add]
    exact add_le_add hb le_rfl

end

def total (d : ℕ) (M : ℝ) :=
  64 * bandCost d + bandCost (d+1) + 8 * outerConstant d M

/-- The discrete geometric bounds recover the uniform quantifiers of PhaseCosts. -/
theorem phase_of_cut {d : ℕ} (κ : Cutoffs) (hcut : CutEstimate d κ) :
    Stability.PhaseCosts (d+1) κ 4 := by
  intro M hM
  have hc := band_pos d
  have hd := band_pos (d+1)
  have he := outerConstant_pos d M
  refine ⟨total d M,by unfold total; positivity,?_⟩
  intro l τ ε hl ht hε
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop τ⁻¹,
    eventually_ge_atTop (Real.pi * 2^d / ε)] with R hr hrτ hrε
  have hr' := zero_lt_one.trans_le hr
  have hτ : R⁻¹ ≤ τ := (inv_le_iff_one_le_mul₀' hr').mpr
    ((inv_le_iff_one_le_mul₀ ht.1).mp hrτ)
  obtain ⟨S,hS⟩ := disk_exists d hr' ht.1.le
  let D : Disk d R τ := ⟨S,hS⟩
  intro f U hf hu V hv
  obtain ⟨i,j,hij,hi,hj⟩ := split_index hcut D hr hτ ht.2 hM hl hf hu hv
  refine ⟨i,j,hij,?_,?_⟩
  · rw [← mul_div_assoc,div_le_iff₀ (pow_pos hr' _)]
    have ha := mean_nonneg hr' hu
    have hcost := mul_le_mul_of_nonneg_right (D.inverse_trace hr hτ) (mul_nonneg hr'.le ha)
    have hfree := mul_le_mul_of_nonneg_left (D.free_trace hr' ht.1) hr'.le
    have hdim := mul_le_mul_of_nonneg_left (D.size hr ht.1) Real.pi_pos.le
    have hsmall := mul_le_mul_of_nonneg_right ((div_le_iff₀ hε).mp hrε) (pow_nonneg hr'.le d)
    have hrest : 0 ≤ (bandCost (d+1) + 8 * outerConstant d M) * Stability.average R U *
        (R^d * R) := by positivity
    rw [cutBudget,D.cutoff_trace hr' ht.2] at hi
    rw [pow_succ,total]
    linarith only [hcost,hfree,hdim,hsmall,hrest,hi]
  · refine ((div_le_iff₀ (pow_pos hr' _)).mpr hj).trans ?_
    have ha := mean_nonneg hr' hu
    rw [mul_add]
    refine le_trans (add_le_add (mul_le_mul_of_nonneg_right ?_ ht.1.le)
      (mul_le_mul_of_nonneg_right ?_ ha)) (le_add_of_nonneg_right hε.le) <;>
      unfold total <;> linarith

end Packing.PhaseCosts
