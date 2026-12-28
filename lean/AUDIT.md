# Kernel axiom audit

Lean reported dependencies for 15 distinct declarations in 15 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 0.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `DrumPacking.Paper.corollary_7_3` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `DrumPacking.Paper.corollary_9_2` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `DrumPacking.Paper.proposition_8_1` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `DrumPacking.Paper.theorem_2_1` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `DrumPacking.Paper.theorem_3_1` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `DrumPacking.Paper.theorem_4_1` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `DrumPacking.Paper.theorem_5_1` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `DrumPacking.Paper.theorem_6_1` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `DrumPacking.Paper.theorem_7_1` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `DrumPacking.Paper.theorem_9_1` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `Packing.Extraction.projection_bound` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `Packing.Paper.lemma_2_2` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `Packing.Paper.lemma_3_2` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `Packing.Paper.lemma_3_3` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `Packing.Shell.lemma_2_3` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
