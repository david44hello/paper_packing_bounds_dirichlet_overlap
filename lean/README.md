<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

The library covers all 15 numbered results. Six have no additional proof hypotheses. Nine take cited external inputs on phase comparison, Gaussian eigenvalues or sections and translations of a domain. These inputs are explicit hypotheses and are not proved here. No custom Lean axioms are used. Ten results are selected for comparison, four without extra proof hypotheses and six with them.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | The proofs check in Lean’s kernel. | Passed |
| nanoda | A separate kernel checked the exported proofs of the mapped results. | Passed |
| Comparator | The ten selected theorems match their Lean comparison statements. | Passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_packing_bounds_dirichlet_overlap/
<!-- LIVE-LINKS-END -->

Theorem numbers as in version 1 of the paper.

# The Classical Packing Bound for Dirichlet Drum Eigenvalues Always Has Room to Spare, and Slight Overlap of the Copies Costs Little

Dave Goel · version 1

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_packing_bounds_dirichlet_overlap). The [claim map](CLAIM_MAP.tsv) lists all 15 results. The [reading guide](WHAT_TO_READ.md) describes the proofs, hypotheses, source locations and conventions.

A frequency k corresponds to energy k². The Dirichlet count includes equality and multiplicity. For a bounded nonempty open tile in dimension at least two, the classical upper-density bound for disjoint rigid copies in cubes is strict at every positive frequency. For overlapping copies the error depends on the overlap fraction. Proposition 8.1 requires the section and filling conditions. Corollary 9.2 also requires the packing conditions. They leave the general Pólya conjecture open.

## Results selected for comparison

The four estimates in this table have no extra proof hypotheses. Dimensions are at least two. For the nested estimates and lower-energy filling, F and S are bounded open sets with F contained in S and 0 < t < 1/32. The packing estimates use the upper density of disjoint rigid copies of a bounded nonempty open set in cubes, at any positive frequency. The library includes the proofs of the count and Riesz estimates that they use from the [paper on Riesz means, version 2](https://doi.org/10.5281/zenodo.25666736).

| Result | Scope |
| --- | --- |
| Theorem 2.1 | Torsion bounds on the count for nested bounded open sets and for disjoint rigid copies in large cubes, in dimension at least two. |
| Theorem 4.1 | The corresponding chord bounds. The nested estimate permits a different unit direction on each of finitely many disjoint open pieces of F. The packing bound permits any unit direction. |
| Theorem 5.1 | Partial torsion and chord savings for nonempty open subsets of a product of a bounded nonempty open base of positive dimension with a cube of dimension at least two. Both bounds hold at every finite positive side length and positive frequency. The chord estimate uses finitely many disjoint bounded open pieces with unit directions in the cube factor. |
| Theorem 6.1 | For positive enclosing volume and a finite disjoint decomposition of F into open pieces with unit directions, the count bound uses the smaller of the torsion and chord costs and an error involving the enclosing heat loss. |

The six results below hold in dimension at least two. They are deductions from the named outside inputs. The cited external inputs are explicit hypotheses of the Lean theorems. They are not proved here. The [statement file](RegistryChallenge.lean) gives each hypothesis in full. The [guide](WHAT_TO_READ.md) identifies the precise earlier estimates.

| Result | Conclusion and conditions | Extra proof hypotheses |
| --- | --- | --- |
| Theorem 3.1 | Stability for nested bounded open sets with positive enclosing volume and an almost everywhere bounded, measurable, nonnegative attractive potential. Includes the cube estimate and the zero-potential criterion for asymptotic equality when the enclosing loss is negligible relative to the volume. | RealTransfer |
| Theorem 7.1 | Extraction from a finite family of bounded open sets with positive total volume, including all translates by a discrete subgroup. At each positive frequency the same subsets work for every relative frequency increase between zero and one half. | StandardFK, Profile and Complementary for a common function |
| Corollary 7.3 | A finite family of bounded open pieces with positive total volume in a bounded open container, with trivial translation group, frequency k > 0, relative increase 0 < ζ < 1/2 and 0 < t < 1/32. | The same three Gaussian inputs |
| Proposition 8.1 | High frequencies for bounded nonempty open stacks in dimension at least three, with almost every section convex and contained in a translate of a fixed box, and a fixed positive filling fraction relative to the measure of occupied heights times the box volume. Frequency times the shortest box side must reach a threshold depending only on dimension and filling fraction. | For each transverse dimension m ≥ 2, A2 and StripLocalization for one common Hemisphere, and the translation estimate B1 |
| Theorem 9.1 | Torsion, chord and heat-loss gains in products at limiting copy-volume density between one half and two counting multiplicity, with overlap error. With one free coordinate, the hypothesis is the Pólya bound on the base for positive energies up to 9k²/4 at input frequency k. | RealTransfer and the three Gaussian inputs |
| Corollary 9.2 | A strict deficit at every positive frequency for the stacks of Proposition 8.1 at sufficiently high packing density and sufficiently small overlap. With one free coordinate, the base bound is required at all positive energies. | RealTransfer, the three Gaussian inputs and the three section inputs |

For Theorem 9.1 and Corollary 9.2, the tile and the base are bounded nonempty open sets. There is at least one free coordinate. The positive side lengths of the product boxes in the free directions tend to infinity. The configurations of rigid copies in these boxes have limiting copy-volume density in [1/2,2] counting multiplicity and overlap bounded by α in [0,1] whenever the collection has positive volume. The chord estimate in Theorem 9.1 allows any unit direction. Corollary 9.2 additionally requires the stack hypotheses of Proposition 8.1, density at least 1 − ε and overlap at most ε for sufficiently small positive ε. It uses StandardFK in every dimension d ≥ 2 for one common profile and the section and translation inputs in every transverse dimension m ≥ 2.

The finite real transfer estimate and the section and translation inputs come from [the high-frequency paper, version 2](https://doi.org/10.5281/zenodo.25668187). The Gaussian inputs come from [Carbotti, Cito, La Manna and Pallara](https://arxiv.org/abs/2312.05146v2) and [Beck and Jerison](https://arxiv.org/abs/2102.00571v1). These cited results are assumed here in the stated forms.

## Supporting lemmas in the library

Five supporting lemmas are outside the comparison. Lemmas 2.2 and 2.3 prove the spectral shell and angular integral estimates with no extra proof hypotheses. Lemmas 3.2 and 3.3 use RealTransfer for the strict torus index with fixed parameters as the side length tends to infinity. The bounds are uniform in measurable fields between zero and one almost everywhere. Lemma 3.3 omits modes whose squared wave number differs from one by less than b and permits a bounded nonnegative attractive potential. Lemma 7.2 uses the three Gaussian inputs for bounded open sets, including empty sets. It bounds the product of the spectral projection norms through energy one in terms of the intersection volume in the open unit ball about the point. [PrintAxioms.lean](PrintAxioms.lean) reports kernel dependencies for the ten comparison targets. The verification script checks all 15 mapped results. An axiom list alone does not show the arguments of a theorem.

The library also includes the directional heat-loss estimate and periodic packing applications after Theorem 9.1. The three-dimensional example with a one-dimensional horizontal lattice keeps height as the first coordinate and uses the strict planar bound at every positive energy from [the ball-section theorem](https://doi.org/10.5281/zenodo.25667559). This is separate from the 15 numbered results and their assumption counts. See the guide for the geometry and the full list of inputs.

## How to verify

Install [elan](https://github.com/leanprover/elan), Git, Python 3 and a shell with Bash and sha256sum. The project pins Lean 4.37.1 and the Mathlib revision in [lake-manifest.json](lake-manifest.json). Run this command from the lean directory.

```sh
bash scripts/check.sh
```

The final line of a successful run is `PASS Build, source scan and mapped declaration audit.` To compare the ten proved statements with their independent specifications, use `lake comparator` with [comparator.json](comparator.json). The [solution](RegistrySolution.lean) imports the proofs. Only the independent statement file contains open proof bodies, one per comparison target.

Copyright (C) Dave Goel 2026–now. New Lean work and documentation in this distribution are licensed under CC BY-NC-SA 4.0. See [LICENSE](../LICENSE). Earlier grants and third-party terms are preserved. See [THIRD_PARTY.md](THIRD_PARTY.md).
