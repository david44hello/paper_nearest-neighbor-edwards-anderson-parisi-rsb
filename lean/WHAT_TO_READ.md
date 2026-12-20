# Reading the spin glass proofs

**Scope.** Lean proves several steps directly for finite networks, finite spin laws and matrix paths. The main limiting theorems are implications. In particular, the library does not construct the enriched comparison covers or establish the passage from the finite networks to the required cavity field laws. The vector proof needs analytic data for the one-site recursion and the Hamilton–Jacobi evolution. The existence of all these inputs for the spin glass models remains open in Lean.

Start with [the claim map](CLAIM_MAP.tsv) and [the 28 statements](SpinGlass/Paper/Statements.lean). The letters distinguish parts of eight numbered results. For the strongest combined deductions, read [Application](SpinGlass/Proofs/Application.lean) for Theorem 1.1 and [VectorApplication](SpinGlass/Proofs/VectorApplication.lean) for Theorem 3.1 and Proposition 3.2. [The supporting index](SUPPORT.tsv) locates the other proofs. All declaration names below are relative to `SpinGlass`.

## A finite calculation to start with

[Lemma 5.3(c,d)](SpinGlass/Proofs/TwoSpin.lean) gives a path contraction for either sign, including overlaps of magnitude one. The two diagonal entries are equal and the two off-diagonal entries are equal. Clipping at the scalar quantile separates their changes into two parts. For the squared distance, the upper bound involves twice a clipped square at twice the mass coordinate minus the same square at the original coordinate. On integration, the contribution below mass one cancels. The extended quantile is one on the remaining interval. The same computation with an exact identity gives the squared norm.

This proof uses the stated bounds and monotonicity of the quantile and its extension. It needs no differentiability. [The covariance argument](SpinGlass/Proofs/Covariance.lean) for Theorem 2.1(e) identifies the range and positivity on the span of spin differences by a weighted sum of squares. These three results need no additional analytic hypotheses.

## From pressure to local arrays

### The estimates on classes

[Network](SpinGlass/Defs/Network.lean) defines the zero-field Gaussian Hamiltonian on unordered pairs, the finite Gibbs probabilities and the weighted neighborhood overlaps. The kernels are symmetric and stochastic with nonnegative entries. Diagonal entries are allowed. The diagonal bond energy is omitted because it is constant across configurations.

[Pressure](SpinGlass/Defs/Pressure.lean) defines both the corrected negative pressure of vector configurations and the ordinary pair pressure. Proposition 4.1 uses a fixed continuous profile for each subset and slope. In [the comparison argument](SpinGlass/Proofs/Pressure.lean), a backward variation excludes positive times at a minimum after the drift penalty is increased slightly. Decreasing the penalty gives the bound, with the same covers, auxiliary matching, refinements and uniform errors.

**Open in this argument.** The symbols for the constrained grid recursion and enriched profiles must be realized by the stochastic model. The hypotheses supply the deterministic cover construction, empirical matching, boundedness of the site infima, endpoint estimates and local drift comparison. The synchronization of the full row overlaps, the perturbations and the continuum passage are among the missing analytic steps of Section 4. Aronow and Lopatto's high-dimensional pressure comparison, Section 4, provides background for this construction.

For Proposition 5.1, [Trial](SpinGlass/Proofs/Trial.lean) takes a representation of the slopes and truncated tails in a real inner product space. It assumes the readout on the upper half, the two-spin distances and pairings, a one-site infimum, a local quadratic bound and a uniform endpoint gain. [Tail](SpinGlass/Proofs/Tail.lean) uses the inverse excess to prove tail monotonicity. [Slope](SpinGlass/Proofs/Slope.lean) uses the contraction to compare the two spatial energies. [Gain](SpinGlass/Proofs/Gain.lean) changes the slope only on the interior sites. It bounds the omitted contribution using their complement and proves the pressure loss with coefficient `min (c * ε) (η / 8)`. This coefficient is positive and independent of network size.

The continuum affine comparison on the pair classes and the realization of the trial data remain inputs. In particular, the library supplies no general derivation of the continuum pair cover from the finite-grid result. For Lemma 5.2, [Scalar](SpinGlass/Proofs/Scalar.lean) assumes the scalar contact identity, the differentiated moment formula and the tilted heat estimates. It derives strict increase, convergence to one, the derivative bound and monotonicity of the inverse excess. For Lemma 5.3(a,b), the split recursion and its moments still require justification. The companion `intercept_from_recursion` computes the extra pairing using the identity of the inverse on the support.

### The network limit

1. [Concentration](SpinGlass/Proofs/Concentration.lean) derives the single-event bound from a Gaussian exponential-moment inequality for Euclidean Lipschitz functions and convergence of the scalar pressure. It proves the Lipschitz estimates for the actual finite Hamiltonian and log partition functions. [Sync](SpinGlass/Proofs/Sync.lean) controls empty and overlapping classes and derives vanishing mean-square edge error. This is the spatial synchronization assertion. The separate identification of the limiting energy moment by temperature differentiation is outside this deduction.
2. [Projection](SpinGlass/Proofs/Projection.lean) proves the bin comparison with a cut error uniform in the interpolation parameter. [Tilt](SpinGlass/Proofs/Tilt.lean), [TiltUnion](SpinGlass/Proofs/TiltUnion.lean) and [TiltLimit](SpinGlass/Proofs/TiltLimit.lean) bound the tilted pressure first on one class and then on the union. The asymptotic upper bound requires a pair cover for the chosen sequence of interpolated kernels with matching for the original kernel and exact projection on the starting bins. The existence of some cover in `ModelInputs.profiles` alone does not imply this requirement.
3. [Limits](SpinGlass/Defs/Limits.lean) specifies the remaining cavity assumptions. Every subsequence must have a further limit with the Gram, symmetry, radius, balance and conditional-field consequences recorded in `Cavity`. In particular, the implication from sphere concentration to the conditional identities, ultrametricity, marginal and triangle sign condition is supplied. The interpolation for arbitrary tuples, local spin moments, cavity convergence, conditional field identification and validity of that implication for the model remain open. [Limit](SpinGlass/Proofs/Limit.lean) uses the strict scalar deficit and its zero expectation to force the radius, then deduces convergence by subsequences.
4. [SquaredOverlap](SpinGlass/Proofs/SquaredOverlap.lean) verifies the squared Gram and test identities for both candidate arrays. It uses off-diagonal uniqueness at the squared marginal, with symmetry and diagonal one on both sides. [SignRecovery](SpinGlass/Proofs/SignRecovery.lean) finds consistent signs on every component of nonzero entries and integrates over sign sequences. The hypotheses identify the target by its nonnegative marginal, Gram completion, exchangeability and overlap identities. The interpretation of this target and scalar functional as the Sherrington–Kirkpatrick cascade and Parisi functional is external.
5. [WalkTests](SpinGlass/Proofs/WalkTests.lean) proves the bounded-walk estimate from the single-edge fluctuation. The endpoint laws allow dependent choices subject to the stated finite-time domination, with sites sampled independently of the disorder and replicas. [Torus](SpinGlass/Proofs/Torus.lean) uses actual coordinate symmetries, including the reversal of ordered bond labels in [Relabel](SpinGlass/Proofs/Relabel.lean). The side length is arbitrary in every dimension. The volume-first proof chooses one sufficiently accurate periodic box separately for each test and dimension.
6. [Moments](SpinGlass/Proofs/Moments.lean) and [Variance](SpinGlass/Proofs/Variance.lean) prove the one-third variance formula using two disjoint pairs and two applications of the conditional identities. The [approximation argument](SpinGlass/Proofs/Approximation.lean) allows bounded Borel tests continuous almost everywhere under the Parisi measure.

Weak convergence is expressed by finite continuous tests. For random sampling laws the tests are mixed moments on disjoint blocks of replica labels, evaluated on the same diagonal copy of the array. The general equivalence of this characterization with weak convergence of measures on the compact space of laws is used for interpretation. The proofs do not build that second space of probability measures.

## The vector variational formula

[Vector](SpinGlass/Defs/Vector.lean) defines the path classes, positive semidefinite order, integrated matrix pairing and entropy objective. The radius in Theorem 2.1 is the largest spin norm. The symbol in Proposition 4.1 denotes its square.

* [Grid](SpinGlass/Proofs/Grid.lean) proves the two remainder estimates and the slope bound from the derivatives and variation tests of a common bilinear Hessian on approximating segments. The step identity uses the successive heat and Hessian relations. The continuous extension uses agreement with the finite recursion, a mean-value representation, a dual estimate and step density.
* [KernelTests](SpinGlass/Proofs/KernelTests.lean) gives a way to construct the variation data. The finite prefix equations, including the terminal increment, give nonnegative weights. Two squares and swap symmetry give the correction and polarization estimates. [TraceKernel](SpinGlass/Proofs/TraceKernel.lean) constructs the directional tests using covariance domination, the two Jensen bounds and the grid integral. The inputs still include the tilted-law realization, the logarithmic ratio and Gaussian moment estimates, copy and conditional moment identities, trace and divergence identities, precision bounds, differentiation and convergence of the approximations.
* [Flow](SpinGlass/Proofs/Flow.lean) proves initial convexity by interpolation and finite-law approximation, and properness from the supplied variance identities. The fixed-law value is the least upper bound of the real numbers that one bounded path makes lower bounds for every bounded inner trial. An inner infimum of minus infinity contributes no real bound. The entropy minimum uses finite relative entropy. There is no exchange of the minimum over laws with the evolution at fixed law.
* [Selection](SpinGlass/Proofs/Selection.lean) proves that a maximizing path can be chosen stationary. The argument uses a second maximization of a weighted trace among the optimizers. [PathCone](SpinGlass/Proofs/PathCone.lean) supplies the cone operations, rank-one separation and uniqueness tests for symmetric square-integrable fields. [StrictTie](SpinGlass/Proofs/StrictTie.lean) proves strictness and upgrades equality of canonical representatives from almost everywhere to pointwise. The statement allows more than one stationary solution.

The functions for the enriched free energy, constrained initial value, Hamiltonian gradient and evolution are input data. Their realization, the variance identities, the convergence of the finite laws and gradients, compactness and density statements, and the first variation, gradient bounds and integrated mean-value relation in `SelectionInputs` remain to be supplied. The proofs of the path geometry and strictness are incorporated in `vector_formulas` and `vector_maximum`.

## Outside results and scope

These references identify the mathematical inputs. The proofs use explicit hypotheses. The model-specific verifications listed above remain necessary.

* Goel, *Parisi's replica symmetry breaking proved for fixed-range spin glasses in high dimensions*, Theorem 2.1, supplies the scalar pressure convergence for diffuse profiles. Its more restrictive array theorem is not used.
* Lopatto, *Full replica symmetry breaking in the Sherrington–Kirkpatrick model*, Theorem 1.1 and Sections 2 and 4, supplies the support result and scalar background. The continuation above time one uses additional estimates.
* Aronow and Lopatto, *Overlap structure of mixed even p-spin models*, Sections 2–7, in particular Lemma 5.3 and Propositions 6.1 and 7.1, provide the scalar deficit, the sphere theorem and the basis of the uniqueness input respectively. The application of the sphere theorem needs the field-law hypotheses in covariance coordinates.
* Chen, Ho and Issa, *A formula for the free energy of non-convex vector spin glasses*, Theorem 1.1, Definition 5.2, Lemma 2.2 and Proposition 6.1, provide the Hamilton–Jacobi minimum and regularity background. Chen and Xia, *Hamilton–Jacobi equations from mean-field spin glasses*, Theorem 4.7(3), equation (4.17), gives the fixed-law representation with the appropriate initial-data and Hamiltonian hypotheses. Identifying the evolution and checking those hypotheses in the Gaussian setting remain part of the application.

## Verification

Run the [build and audit](README.md#how-to-verify) first. Lean and Mathlib are pinned to 4.35.0. The solution has no open proof bodies. The comparison file deliberately has 28 open bodies, one for each statement. Some assumptions remain in the signatures even when the solution proves the corresponding fact directly. Lean may warn about these unused arguments.

On a system supporting the Lean comparison sandbox, run the following from the same directory. The configuration asks Lake to locate `nanoda_bin` by name. Put the pinned toolchain’s binary directory first on the search path so the matching executable is available.

```bash
prefix=$(lean --print-prefix) &&
export PATH="$prefix/bin:$PATH" &&
command -v nanoda_bin &&
lake comparator &&
lake comparator --paranoid
```

[Challenge](Challenge.lean) imports the definitions. [Solution](Solution.lean) imports the completed library. [The configuration](comparator.json) lists the 28 comparison targets. Comparison checks the formal types and their proofs. The other 290 named results are listed separately in [Supporting](Supporting.lean). The ten names in [PrintAxioms](PrintAxioms.lean) repeat comparison targets. The [audit](AUDIT.md) distinguishes the two lists.

The standard comparison asks the Lean kernel and NanoDa to check the solution. Paranoid mode uses the bundled Lean paranoid checker, lean4lean, NanoDa, con-leche and con-ron in addition to the Lean default kernel. Repeated runs of the same implementation count as separate runs only.

The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. Kernel replay and export checks concern the safe declarations. Both exclude unsafe or partial compiler-generated support code. Proofs can depend on the hypotheses in their types even when the axiom report lists only these three axioms.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0. See LICENSE.
