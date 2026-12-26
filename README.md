# The Classical Packing Bound for Dirichlet Drum Eigenvalues Always Has Room to Spare, and Slight Overlap of the Copies Costs Little

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-26)  
**Permanent record:** https://mathpreprints.org/MQJSZ.MJSZH  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25665551  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25665550

## Abstract

Pólya conjectured in 1954 that the number of Dirichlet eigenvalues of a bounded open set up to any energy is at most the leading term of Weyl's law. If rigid copies of the set pack large cubes with density $\rho$, a classical argument proves this bound for $\rho$ times the number of eigenvalues. In every dimension $d\ge2$ we show that this packing bound is never attained by a bounded nonempty open set. At every positive frequency we bound the relative gain from below, up to a dimensional constant, in terms of the torsional rigidity of the set, and also in terms of the average over the set of its chord length in a fixed direction. Slight overlap of the copies costs little: if the volumes of the copies, counted with multiplicity, have density $1/2\le\rho\le2$, it adds a relative error of at most a constant times a power of the overlap fraction, uniformly in the frequency. For this we extract disjoint open subsets from the overlapping copies. If we raise the frequency by a small factor, the number of eigenvalues lost is at most a constant times the Weyl term times a power of the overlap fraction, divided by the relative increase in frequency. For a bounded open set inside another one, the eigenvalue count falls below the Weyl term of the enclosing set by an amount controlled by the missing volume and the Dirichlet heat loss, up to an error linear in the heat loss of the enclosing set. When this error is negligible relative to the volume, we characterize asymptotic equality with the enclosing Weyl term at a single energy. In dimension $d\ge3$ we apply these estimates to stacks, which are sets whose parallel sections are almost all convex or empty, here with each section in a translate of a fixed box. A stack that fills a fixed fraction of its boxes satisfies Pólya's conjecture with strict inequality at every frequency if its copies pack large cubes, or products of a bounded open set with large cubes of dimension at least two, sufficiently densely and with sufficiently small overlap, however the sections move. For packings of lower density the gain need not make up for the factor $\rho$, and the conjecture remains open.

## Contents

- `paper/packing_bounds_overlap_v1.pdf`: the paper (v1, 25 pages).
- `paper/packing_bounds_overlap_v1.tex`: its LaTeX source.
- `SHA256SUMS`: checksums of the files.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-26 19:15:28 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981726** (`2026-12-26 19:40:03 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
