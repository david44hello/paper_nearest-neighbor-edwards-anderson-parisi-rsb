# Kernel axiom audit

Lean reported dependencies for 26 distinct declarations in 26 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 2.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `SpinGlass.Gap.exists_level` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpinGlass.Gap.pairPath_dist` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpinGlass.Gap.pair_support` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpinGlass.absolute_overlap` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpinGlass.affine_bound` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpinGlass.bounded_walks` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpinGlass.cascade_exists` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpinGlass.conditional_overlap` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpinGlass.covariance_span` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpinGlass.hopf_formula` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpinGlass.local_moments` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpinGlass.not_self_averaging` | 28 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpinGlass.overlap_sync` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpinGlass.pair_estimate` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpinGlass.path_convexity` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpinGlass.regular_graphs` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpinGlass.root_array` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpinGlass.single_maximum` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpinGlass.step_limits` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpinGlass.torus_sites` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpinGlass.transfer` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpinGlass.ultrametric` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpinGlass.uniform_root` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpinGlass.variance_root` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpinGlass.variance_torus` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpinGlass.volume_first` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
