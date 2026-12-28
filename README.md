# The Classical Packing Bound for Dirichlet Drum Eigenvalues Always Has Room to Spare, and Slight Overlap of the Copies Costs Little

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (2026-12-28)  
**Permanent record:** https://mathpreprints.org/MQJSZ.MJSZH  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25711503  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25665550

## Abstract

Pólya conjectured in 1954 that the number of Dirichlet eigenvalues of a bounded open set up to any energy is at most the leading term of Weyl's law. If rigid copies of the set pack large cubes with density ρ, a classical argument proves this bound for ρ times the number of eigenvalues. In every dimension d ≥ 2 we show that this packing bound is never attained by a bounded nonempty open set. At every positive frequency we bound the relative gain from below, up to a dimensional constant, in terms of the torsional rigidity of the set, and also in terms of the average over the set of its chord length in a fixed direction. Slight overlap of the copies costs little: if the volumes of the copies, counted with multiplicity, have density 1/2 ≤ ρ ≤ 2, it adds a relative error of at most a constant times a power of the overlap fraction, uniformly in the frequency. For this we extract disjoint open subsets from the overlapping copies. If we raise the frequency by a small factor, the number of eigenvalues lost is at most a constant times the Weyl term times a power of the overlap fraction, divided by the relative increase in frequency. For a bounded open set inside another one, the eigenvalue count falls below the Weyl term of the enclosing set by an amount controlled by the missing volume and the Dirichlet heat loss, up to an error linear in the heat loss of the enclosing set. When this error is negligible relative to the volume, we characterize asymptotic equality with the enclosing Weyl term at a single energy. In dimension d ≥ 3 we apply these estimates to stacks, which are sets whose parallel sections are almost all convex or empty, here with each section in a translate of a fixed box. A stack that fills a fixed fraction of its boxes satisfies Pólya's conjecture with strict inequality at every frequency if its copies pack large cubes, or products of a bounded open set with large cubes of dimension at least two, sufficiently densely and with sufficiently small overlap, however the sections move. For packings of lower density the gain need not make up for the factor ρ, and the conjecture remains open.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_packing_bounds_dirichlet_overlap/tree/main/lean

Lean 4 (`v4.37.1`) checked proofs of all 15 numbered results of version 1 (6 without additional proof hypotheses and 9 conditional on cited external inputs passed as explicit theorem hypotheses), with 10 selected results compared against `lean/RegistryChallenge.lean` via `lake comparator` (4 unconditional: Theorems 2.1, 4.1, 5.1, and 6.1; 6 conditional: Theorems 3.1, 7.1, and 9.1, Corollaries 7.3 and 9.2, and Proposition 8.1), and `nanoda` independently verified the exported proofs. The cited external inputs—assumed as explicit theorem hypotheses rather than proved in this package—are: the finite real transfer estimate (`RealTransfer`) and the section and translation inputs (`Hemisphere`/`A2`, `StripLocalization`, `B1`) from [version 2 of the high-frequency paper](https://doi.org/10.5281/zenodo.25668187), and the Gaussian eigenvalue estimates (`StandardFK`, `Profile`, `Complementary`) from [Carbotti, Cito, La Manna, and Pallara](https://arxiv.org/abs/2312.05146v2) and [Beck and Jerison](https://arxiv.org/abs/2102.00571v1). Five supporting lemmas (`2.2`, `2.3`, `3.2`, `3.3`, `7.2`) are proved in the library outside the 10-target comparison. There are no custom axioms (only Lean's three standard axioms). Details are in [`lean/README.md`](lean/README.md), [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md), and [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv).

Theorem numbers as in version 1 of the paper.

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_packing_bounds_dirichlet_overlap/

## Contents

- `paper/packing_bounds_overlap_v2.pdf`: the paper (v2, 25 pages).
- `paper/packing_bounds_overlap_v2.tex`: its LaTeX source.
- `lean/`: the Lean 4 formalization (see [`lean/README.md`](lean/README.md)).
- `LICENSE`, `NOTICE`, `third_party/`: repository license and third-party upstream notices.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- Original Lean 4 proofs and repository documentation: Copyright (C) Dave Goel 2026–now. All rights reserved. See [`LICENSE`](LICENSE).
- Earlier grants and upstream Apache-2.0 terms for third-party components under `lean/third_party/` and `lean/Drum/` remain in force; see [`NOTICE`](NOTICE), [`lean/THIRD_PARTY.md`](lean/THIRD_PARTY.md), and `third_party/`.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1-lean`** — [`timestamps/v1-lean/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_packing_bounds_dirichlet_overlap/blob/main/timestamps/v1-lean/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1-lean/SHA256SUMS.txt`](https://github.com/david44hello/paper_packing_bounds_dirichlet_overlap/blob/main/timestamps/v1-lean/SHA256SUMS.txt) (2,791 files: lean/) | RFC 3161 (DigiCert): `2026-12-28 08:52:40 UTC` (verified) | Bitcoin (OpenTimestamps): Pending Bitcoin confirmation (submitted `2026-12-28 08:52 UTC`)
- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_packing_bounds_dirichlet_overlap/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_packing_bounds_dirichlet_overlap/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-26 19:15:28 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981726** (`2026-12-26 19:40:03 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_packing_bounds_dirichlet_overlap/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_packing_bounds_dirichlet_overlap/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-28 09:26:29 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981984** (`2026-12-28 09:34:15 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
