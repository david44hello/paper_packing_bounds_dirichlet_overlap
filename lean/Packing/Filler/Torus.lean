-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 0.10 - Combine linear constraints and Fourier row data with the two periodic angular bounds.
module
public import Packing.Core
public import Packing.Filler.Counting
public import Packing.Filler.Cover
public import Packing.Filler.Tests

@[expose] public noncomputable section
open MeasureTheory Set
namespace Packing.Filler

open scoped InnerProductSpace
open Module Filter Topology

variable {d J K a m N : ℕ} {R t γ C H A ε : ℝ} {D : Count d} {Z : Cell d}
  {P : Fin m → Set (X d)} {e : Fin m → X d} {E : Finset (Lattice d)}

/-- Counting the free mode and Taylor conditions only requires the target
dimension. There is no independence assumption on their defining functionals. -/
structure Constraints (N a k : ℕ) where
  free : ℕ
  trialDim : ℕ
  map : (Fin trialDim → ℂ) →ₗ[ℂ] (Fin free → ℂ) × (Fin N → Fin a → Fin k → ℂ)

def Constraints.remaining {k : ℕ} (L : Constraints N a k) := finrank ℂ (LinearMap.ker L.map)

theorem Constraints.dimension {k : ℕ} (L : Constraints N a k) :
    L.trialDim ≤ L.free + N * (a * k) + L.remaining := by
  have h := (LinearMap.range L.map).finrank_le
  have he := L.map.finrank_range_add_finrank_ker
  simp [Module.finrank_prod, Module.finrank_pi_fintype] at h he
  unfold remaining
  omega

/-- Squared torsion field energy, scaled by R^d. For a repeated field with
R^(-d) Fourier normalization, the budget is copies times the cell torsion. -/
def TorsionEnergy (R : ℝ) (K₀ : Lattice d → ℂ) (M : ℝ) : Prop :=
  ∃ a : Lattice d → ℝ, (∀ l, 0 ≤ a l) ∧
    (∀ l, ‖K₀ l‖ ^ 2 ≤ ‖frequency R l‖ ^ 2 * a l) ∧
    ∀ s : Finset (Lattice d), R ^ d * ∑ l ∈ s, a l ≤ M

/-- Periodic form of the Gaussian ball-growth estimate of §4. -/
def ChordGrowth (R : ℝ) (K₀ : Lattice d → ℂ) (M : ℝ) : Prop :=
  ∀ r : ℝ, 0 < r → ∀ s : Finset (Lattice d), (∀ l ∈ s, ‖frequency R l‖ ≤ r) →
    R ^ d * ∑ l ∈ s, ‖K₀ l‖ ^ 2 ≤ M * r

/-- §2 divergence representation on the U copies, including the stated
Fourier coefficient bound. No condition is put on a chosen basis. -/
def TorsionField (d : ℕ) : Prop :=
  ∀ {Z : Cell d} {A b R : ℝ} {n : ℕ}, Z.Local A b → 0 < R → 0 < n →
    ∀ P : Places Z R n, ∃ K₀ : Lattice d → ℂ, TestField P K₀ ∧
      TorsionEnergy R K₀ (n * torsion Z.U)

/-- §4 divergence representation and Gaussian ball bound in the periodic
setting. Directions are those of the restricted original pieces. -/
def ChordField (d : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ {Z : Cell d} {A b R : ℝ} {n m : ℕ}, Z.Local A b → 0 < R → 0 < n →
    ∀ P : Places Z R n, ∀ U : Fin m → Set (X d), ∀ e : Fin m → X d, pieces Z.U U e →
      ∃ K₀ : Lattice d → ℂ, TestField P K₀ ∧
        ChordGrowth R K₀ (n * C * chords U e)

/-- Required §2 and §4 lattice estimates for sufficiently large periods.
The cutoff for the period may depend on t. No Dirichlet count occurs here. -/
def PeriodicAngular (d : ℕ) : Prop :=
  ∀ γ : ℝ, 0 < γ → γ < 1 / 4 → ∃ B : ℝ, 0 < B ∧
    ∀ t : ℝ, 0 < t → t < 1 / 32 → ∃ R₀ : ℝ, ∀ R : ℝ, R₀ ≤ R → 0 < R →
      ∀ E : Finset (Lattice d), Wide R γ t E →
        (∀ l : Lattice d, ‖frequency R l‖ ^ 2 * angularSum R t E l ≤
          B * t * psi d t * R ^ d) ∧
        (∀ (K₀ : Lattice d → ℂ) (M : ℝ), 0 ≤ M → ChordGrowth R K₀ M →
          WeightedSum R t E K₀ (B * t * chordRate d t * M))

theorem TorsionEnergy.weighted {K₀ : Lattice d → ℂ} {M B : ℝ}
    (h : TorsionEnergy R K₀ M) (ht : 0 < t) (ht' : t < 1 / 32) (hB : 0 < B)
    (ha : ∀ l, ‖frequency R l‖ ^ 2 * angularSum R t E l ≤ B * t * psi d t * R ^ d) :
    WeightedSum R t E K₀ (B * t * psi d t * M) := by
  obtain ⟨u, hu, hk, hs⟩ := h
  intro s
  have hψ := (rates_nonneg d ht ht').1
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hs s)
    (show 0 ≤ B * t * psi d t by positivity))
  rw [← mul_assoc, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro l _
  have hn : 0 ≤ angularSum R t E l :=
    Finset.sum_nonneg fun _ _ => by unfold invWeight; positivity
  refine (mul_le_mul_of_nonneg_right (hk l) hn).trans ?_
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (ha l) (hu l)

/-- Geometric and spectral data constructed in Packing.LowerTrials. The moment
map acts on the full counted direct sum. Its kernel is given a basis
orthogonal for the shifted energy. Each vector is normalized in L².
The two components have the prescribed Dirichlet supports. -/
structure Torus (D : Count d) (Z : Cell d)
    (K k : ℕ) (C H γ t : ℝ) where
  copies : ℕ
  pos : 0 < copies
  period : ℝ
  period_pos : 0 < period
  scale : period ^ d = copies * vol Z.Q
  conditions : Constraints copies Z.boxes k
  direct : (conditions.trialDim : ℝ) = copies * (D Z.U 1 Z.W + Packing.N Z.G (cutoff γ t))
  freeIdx : Fin conditions.free → Lattice d
  injective : Function.Injective freeIdx
  freeBand : ∀ i, ‖frequency period (freeIdx i)‖ ^ 2 ≤ 1 - t
  shell : Finset (Lattice d)
  wide : Wide period γ t shell
  v : Fin conditions.remaining → Vector period γ t shell
  ortho : Orthonormal ℂ (fun j => (v j).w)
  band : Band
  low : Sample band d period γ t C
  errors : ErrorRows v band K H (width d K) (copies * Z.mass)
  places : Places Z period copies
  components : Components v places

/-- The required §3 repetition argument with the new lower energy, the
Taylor constraints and the error-row identities. This input is independent
of the divergence fields, the angular estimates and the lattice counts. -/
def Repetition (d : ℕ) (D : Count d) (A : ℝ) : Prop :=
  ∀ γ : ℝ, 0 < γ → γ < 1 / 4 →
  ∃ C H : ℝ, 0 < C ∧ 1 ≤ H ∧ ∀ K : ℕ, 1 ≤ K → 1 ≤ width d K →
    H * width d K ≤ K →
    ∀ (V : Submodule ℂ (Sphere.S (d - 1) → ℂ)), Module.Finite ℂ V →
    (∀ (a : ℂ) (v : Fin (d - 1) → ℂ), (fun x => taylor K (Sphere.linear a v x)) ∈ V) →
    ∀ Z : Cell d, Z.Valid A (width d K) →
      ∀ t : ℝ, 0 < t → t < 1 / 32 → ∀ R₀ : ℝ,
        ∃ T : Torus D Z K (finrank ℂ V) C H γ t, R₀ ≤ T.period

theorem periodic_trials (hdim : 2 ≤ d) (h : Repetition d D A)
    (hTF : TorsionField d) (hBF : ChordField d) (hangular : PeriodicAngular d) :
    PeriodicTrials d D A := by
  obtain ⟨C₀,hC₀,hBF⟩ := hBF
  intro γ hg hg'
  obtain ⟨C, H, hC, hH, hre⟩ := h γ hg hg'
  obtain ⟨B, hB, hang⟩ := hangular γ hg hg'
  have hlow := lowCost_pos d hC
  let C' := radialCost (lowCost d C) γ + 8 / γ * B + 8 / γ * B * C₀
  have hrad : 0 < radialCost (lowCost d C) γ := by unfold radialCost; positivity
  have hx : 0 < 8 / γ * B := by positivity
  have hy : 0 < 8 / γ * B * C₀ := by positivity
  have h1 : radialCost (lowCost d C) γ ≤ C' := by unfold C'; linarith
  have h2 : 8 / γ * B ≤ C' := by unfold C'; linarith
  have h3 : 8 / γ * B * C₀ ≤ C' := by unfold C'; linarith
  refine ⟨C', H, hrad.trans_le h1, hH, ?_⟩
  intro K hK hw hk V hV hpol m Z P e hz hp t ht ht' ε hε
  obtain ⟨R₀, ha⟩ := hang t ht ht'
  have hd1 : 1 ≤ d := by omega
  have hevent := (eventually_ge_atTop R₀).and (((Free.mesh_limit d).eventually
    (gt_mem_nhds ht)).and (Free.free_bound hd1 ht ht' Z.Q hε))
  obtain ⟨R₁,hR₁⟩ := hevent.exists_forall_of_atTop
  obtain ⟨T, hR⟩ := hre K hK hw hk V hV hpol Z hz t ht ht' R₁
  obtain ⟨hle,hmesh,hfree⟩ := hR₁ T.period hR
  obtain ⟨haT, haB⟩ := ha T.period hle T.period_pos T.shell T.wide
  obtain ⟨low⟩ := T.low.counts hd1 hC ht ht' T.period_pos hmesh.le
  have hm := low.moments hlow ht ht' hg hg'
  obtain ⟨KT, htRep, htEnergy⟩ := hTF hz.toLocal T.period_pos T.pos T.places
  obtain ⟨KB, hbRep, hbGrowth⟩ := hBF hz.toLocal T.period_pos T.pos T.places P e hp
  have htWeight := htEnergy.weighted ht ht' hB haT
  have htr : Reproduces T.places KT T.shell :=
    fun _ _ hf hh _ hp => htRep.reproduces hz.toLocal htWeight hp ht hf hh
  obtain ⟨fieldT⟩ := T.components.rows htr ht hg hg' htWeight
  have hT := fieldT.output ht hg hg' T.ortho htWeight
  have hb : 0 ≤ chords P e := Finset.sum_nonneg fun _ _ =>
    integral_nonneg fun _ => ENNReal.toReal_nonneg
  have hbWeight := haB _ _ (by positivity) hbGrowth
  have hbr : Reproduces T.places KB T.shell :=
    fun _ _ hf hh _ hp => hbRep.reproduces hz.toLocal hbWeight hp ht hf hh
  obtain ⟨fieldB⟩ := T.components.rows hbr ht hg hg' hbWeight
  have hB' := fieldB.output ht hg hg' T.ortho hbWeight
  refine ⟨⟨T.copies, T.pos, T.conditions.remaining, fun j => (T.v j).state,
    T.band, fun j => (T.v j).valid T.wide (T.ortho.norm_eq_one j) ht hg hg', ?_,
    ⟨hm.radial.trans h1, ?_⟩, T.errors.bessel T.ortho, ?_, ?_⟩⟩
  · have hd : (T.conditions.trialDim : ℝ) ≤ T.conditions.free +
        T.copies * ((Z.boxes : ℝ) * finrank ℂ V) + T.conditions.remaining := by
      exact_mod_cast T.conditions.dimension
    have hw := hfree T.copies T.conditions.free T.scale T.freeIdx T.injective T.freeBand
    linarith only [hd, T.direct, hw]
  · exact hm.singular.trans (mul_le_mul_of_nonneg_right h1
      (Real.log_nonneg ((one_le_div ht).mpr (by linarith))))
  · have htors : 0 ≤ torsion Z.U := by
      apply Real.sSup_nonneg
      rintro _ ⟨u, _, rfl⟩
      exact div_nonneg (sq_nonneg _) (integral_nonneg fun _ =>
        Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hψ := (rates_nonneg d ht ht').1
    apply hT.trans
    linarith only [mul_le_mul_of_nonneg_right h2
      (show 0 ≤ T.copies * t * (psi d t * torsion Z.U) by positivity)]
  · have hψ := (rates_nonneg d ht ht').2
    apply hB'.trans
    linarith only [mul_le_mul_of_nonneg_right h3
      (show 0 ≤ T.copies * t * (chordRate d t * chords P e) by positivity)]

end Packing.Filler
