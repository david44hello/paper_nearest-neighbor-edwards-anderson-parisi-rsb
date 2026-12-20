# Scope of the checked results

The [claim map](CLAIM_MAP.tsv) follows all eight numbered mathematical results in the paper. Lowercase letters separate parts for lookup. Theorem 2.1(d) has two entries because the lower estimate requires a common trace bound.

**Three declarations prove their mathematical statements from the object data alone.** These are `Vector.covariance_span`, `pair_contraction` and `pair_norm`, all in the `SpinGlass` namespace. The last two work for every nondecreasing quantile with the stated bounds and extension. The finite covariance result works for every finite positive spin law in the declared setting.

**The remaining 25 declarations prove implications.** The columns headed “inputs” identify the main prerequisites. Some technical premises of the comparison statements are proved separately and become redundant in the final deduction. The [guide](WHAT_TO_READ.md) distinguishes these from prerequisites whose realization in the spin models remains open. The absence of extra axioms in [the audit](AUDIT.md) is compatible with explicit hypotheses of arbitrary mathematical strength.

[The supporting index](SUPPORT.tsv) lists 290 further declarations and their source modules. The 28 comparison targets are separate. The axiom audit covers both lists, with ten comparison targets also printed by [the short probe](PrintAxioms.lean).

## Variations on the paper's arguments

* The path calculation for Lemma 5.3 uses a pointwise decomposition into clipped values and a doubling identity for integrals. It works directly at the endpoints.
* In Section 6 the lower bound on a possibly negative network mode comes from a squared sum on an edge. The proof gives an explicit bound of 22 times the cut for the projection error. It uses no assumption on the sign of the spectrum.
* The variance calculation derives the disjoint-pair identity from the signed-past conditional identities. Metric lower approximations and dominated convergence deal with the permitted discontinuities.
* The reconstruction checks both candidates at the common squared marginal before applying the off-diagonal uniqueness input. The signed law then follows by averaging over independent vertex signs. The diagonal and symmetry conventions are explicit.
* At a fixed spin law the variational formula uses the bounded-path result of Chen and Xia after proving properness and convexity from the supplied data. The common-lower-bound representation covers a negative infinite inner infimum. The finite outer minimum uses only laws of finite relative entropy.

No result establishes a transition in any one fixed dimension or a statement about whole-volume overlaps on arbitrary networks. The joint use of the analytic hypotheses for the specified models is outside this formalization.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0. See LICENSE.
