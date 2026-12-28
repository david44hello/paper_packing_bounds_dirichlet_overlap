# Third-party code in the packing estimates
## version 0.20 - Identify the comparison modification and the source dependencies for Lean 4.37.1.

The 13 files in `third_party/PaperLib/Geometry/Riemannian/HeatKernel/` come from [Google DeepMind Formal Papers](https://github.com/google-deepmind/formal-papers/tree/da9b15ab8c9721efc19d9b9763e6ece65ddc7db7/PaperLib/Geometry/Riemannian/HeatKernel) at commit `da9b15ab8c9721efc19d9b9763e6ece65ddc7db7`. They retain their copyright, contributor notices and references. See [the Apache 2.0 licence](../third_party/LICENSE-PaperLib). This is the import closure of `DomainKernelProperties` within PaperLib. Twelve files are unchanged. `DomainMinimality.lean` extends the supersolution comparison to allow a compact negative region and require the differential inequality only in the open set. It retains the original comparison theorem as a consequence. The modification is marked in the file.

The 2,264 modules under `third_party/TauCeti/` are a source subset of [TauCeti](https://github.com/TauCetiProject/TauCeti/tree/8da081f38942c3b2b4930ac863f772106d6ef9d8) at commit `8da081f38942c3b2b4930ac863f772106d6ef9d8`. They retain their contributor notices. See [the Apache 2.0 licence](../third_party/LICENSE-TauCeti). Both source subsets originally targeted Lean 4.37.0. Here they build from source on 4.37.1.

Lake fetches [Mathlib](https://github.com/leanprover-community/mathlib4/tree/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf) on its original terms. The manifest records all Mathlib dependency revisions.

The 6 additional modules under `third_party/PaperLib/Analysis/` are unchanged files from the same Formal Papers revision and retain the same Apache 2.0 license.

## Earlier proofs by Dave Goel

The files under `Drum/` are the dependencies for Theorems 3.2 and 8.1 of
[the paper on Riesz means below order one](https://doi.org/10.5281/zenodo.25666736),
version 2. The two proofs are assembled in `Packing/Companion/Signed.lean`.
The Picard iteration estimate in `Drum/Proofs/NeumannOriginODE.lean` follows
Yury Kudryashov’s estimate in Mathlib’s `Analysis/ODE/PicardLindelof.lean`
(2021, Apache 2.0) with parameter-dependent matrix data.

The beta integral in `Drum/Proofs/Layer.lean`, `Drum/Proofs/ProjectionBeta.lean`
and `Packing/ProductLimit/Layer.lean` draws on Dave Goel’s
[PolyaSums](https://github.com/david44hello/paper_polya-conjecture-dirichlet-eigenvalue-sums/tree/235abcba84b8c7b74e35f937a65e626cf8c86654/lean/PolyaSums).
The [notice](../third_party/PolyaSums/NOTICE) and
[Apache License 2.0](../third_party/PolyaSums/LICENSE-APACHE) apply to that material.

## Files with revised comments

Only the wording in comments changed in the following TauCeti files. Each file is marked.

- `third_party/TauCeti/Algebra/Lie/Schur.lean`
- `third_party/TauCeti/AlgebraicTopology/Singular/Additivity.lean`
- `third_party/TauCeti/AlgebraicTopology/Singular/Homotopy/Invariance.lean`
- `third_party/TauCeti/Analysis/Calculus/BumpFunction/DerivativeApproximation.lean`
- `third_party/TauCeti/Analysis/Convex/Gauge/Basic.lean`
- `third_party/TauCeti/Analysis/Convex/Separation.lean`
- `third_party/TauCeti/Analysis/Matrix/Spectrum.lean`
- `third_party/TauCeti/Analysis/Normed/Operator/Norming.lean`
- `third_party/TauCeti/Analysis/Normed/Operator/RingOpNorm.lean`
- `third_party/TauCeti/Analysis/PDE/Regularity/Classical.lean`
- `third_party/TauCeti/Analysis/Variational/MinimizingSequence.lean`
- `third_party/TauCeti/CategoryTheory/Limits/Shapes/Products.lean`
- `third_party/TauCeti/Geometry/Manifold/ExtChartAt.lean`
- `third_party/TauCeti/Geometry/Manifold/LocallyFlat/Basic.lean`
- `third_party/TauCeti/Geometry/Manifold/SmoothEmbedding/Extension/Basic.lean`
- `third_party/TauCeti/Geometry/Manifold/VectorBundle/CovariantDerivative/LeviCivita/Basic.lean`
- `third_party/TauCeti/LinearAlgebra/Dimension/Submodule.lean`
- `third_party/TauCeti/LinearAlgebra/Dual/Lemmas.lean`
- `third_party/TauCeti/MeasureTheory/Function/Lp/Operator/Extension.lean`
- `third_party/TauCeti/MeasureTheory/Group/Measure.lean`
- `third_party/TauCeti/MeasureTheory/Group/OpenSubgroup/Basic.lean`
- `third_party/TauCeti/MeasureTheory/Measure/Lebesgue/BrunnMinkowski/Basic.lean`
- `third_party/TauCeti/MeasureTheory/Measure/Mod0MeasureIso.lean`
- `third_party/TauCeti/RingTheory/Huber/RingOfDefinition.lean`
- `third_party/TauCeti/RingTheory/Huber/ZeroSequenceOfUnits.lean`
- `third_party/TauCeti/RingTheory/LocalRing/Basic.lean`
- `third_party/TauCeti/SetTheory/Cardinal/Finite.lean`
- `third_party/TauCeti/Topology/Algebra/InfiniteSum/Constructions.lean`
- `third_party/TauCeti/Topology/Algebra/InfiniteSum/Real.lean`
- `third_party/TauCeti/Topology/Algebra/Module/LinearPMap/Resolvent/Basic.lean`
- `third_party/TauCeti/Topology/Algebra/ProperAction/Basic.lean`
- `third_party/TauCeti/Topology/ContinuousMap/Ascoli.lean`
- `third_party/TauCeti/Topology/JordanCurve/Basic.lean`
- `third_party/TauCeti/Topology/KrullDimension/Basic.lean`
- `third_party/TauCeti/Topology/LimUnder.lean`
- `third_party/TauCeti/Topology/Maps/Proper/Basic.lean`
- `third_party/TauCeti/Topology/MetricSpace/Lebesgue.lean`
- `third_party/TauCeti/Topology/MetricSpace/Thickening.lean`
- `third_party/TauCeti/Topology/OpenPartialHomeomorph/Support.lean`
- `third_party/TauCeti/Topology/Perfect.lean`
