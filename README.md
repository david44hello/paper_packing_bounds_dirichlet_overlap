# The Classical Packing Bound for Dirichlet Drum Eigenvalues Always Has Room to Spare, and Slight Overlap of the Copies Costs Little

Dave Goel · version 1

[The paper](https://doi.org/10.5281/zenodo.25665551) gives the statements. The [Lean overview](lean/README.md) explains the assumptions and checks.

All results concern dimension at least two. The strict packing bound is for bounded nonempty open sets and positive frequencies. The comparison covers ten results. Four have no extra proof hypotheses. Six use explicit hypotheses from cited work. The phase estimate RealTransfer is an input to Theorems 3.1 and 9.1 and Corollary 9.2. The Gaussian estimates StandardFK, Profile and Complementary are inputs to Theorems 7.1 and 9.1 and Corollaries 7.3 and 9.2. The packet and translation inputs A2, StripLocalization and B1 enter Proposition 8.1 and Corollary 9.2. These external inputs are not proved here. Five supporting lemmas are in the library only. The all-frequency result for stacks requires high density, small overlap and the stated section conditions, with a base count bound when there is one free coordinate.

The [Lean folder](lean/) contains the proof library and verification instructions. The [claim map](lean/CLAIM_MAP.tsv) identifies every numbered result in the paper.

Copyright (C) Dave Goel 2026–now. New Lean work and documentation in this distribution are licensed under CC BY-NC-SA 4.0. See [LICENSE](LICENSE).

Earlier grants and third-party terms are preserved. See [the source notices](lean/THIRD_PARTY.md) and the licenses under [third_party](third_party/).
