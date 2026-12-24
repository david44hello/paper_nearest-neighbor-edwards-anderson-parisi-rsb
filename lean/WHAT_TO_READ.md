# What to read

## The short way

1. The four files in `SpinGlass/Paper/` hold the compared theorems. `RegistryChallenge.lean` has the same 18 statements and seven short lemmas that the definitions need, together with all definitions, in one file.
2. `SpinGlass/Definitions.lean` holds all definitions and the results of other papers that are assumed. The files in `SpinGlass/Defs/` have first facts about them.
3. `CLAIM_MAP.tsv` gives for each result of the paper the Lean name, the class (`PROVED`, `OTHER FORM` or `NOT FORMALIZED`) and a note on its form.

The other files of `SpinGlass/Proofs/` hold the proofs. All numbers are those of version 1 of the paper.

The comments above the compared theorems name all hypotheses. The comments in `SpinGlass/Proofs/` and in the files from other libraries (`OAI/`, `CslibFrontier/`) are short descriptions and do not always repeat each hypothesis. What is proved is the Lean statement below the comment.

## What is proved

All compared theorems are in the namespace `SpinGlass`. The statements for Theorem 1.1, Proposition 5.1 and the abstract are for `β > 1`. Only in `cascade_exists` the uniqueness of the Parisi measure is for every `β > 0`, and the limits that define the cascade do not contain `β`. The comment above each theorem names all its conditions.

| Paper | Lean |
| --- | --- |
| Theorem 1.1, first sentence: the local overlap array and the conditional law at a uniform root | `uniform_root` |
| Theorem 1.1: sites reached by bounded numbers of steps of the walk, with copies of the same limit | `bounded_walks` |
| Theorem 1.1, tori: deterministic sites at bounded distances, uniformly in the side length | `torus_sites` |
| Theorem 1.1, tori: the volume to infinity first, along subsequences | `volume_first` |
| Theorem 1.1: the law of the absolute overlap is `μ`, with support `[0,Q]`, `0 < Q < 1` | `absolute_overlap` |
| Theorem 1.1: ultrametricity | `ultrametric` |
| Theorem 1.1: the conditional law of a new absolute overlap | `conditional_overlap` |
| Theorem 1.1: the variance over the root and the disorder | `variance_root` |
| Theorem 1.1, last sentence: on tori the variance over the disorder alone | `variance_torus` |
| Theorem 1.1: the Parisi measure is unique, and the limits that define the cascade exist | `cascade_exists` |
| Theorem 2.1 | `path_convexity`, and `covariance_span` for the range of the covariance |
| Theorem 3.1 | `hopf_formula` |
| Proposition 3.2 | `single_maximum` |
| Section 3: the limits over step paths that define `F_N(t, q)` and `φ_ν(q)` exist | `step_limits` |
| Proposition 5.1 | `pair_estimate` |
| Abstract: regular graphs of diverging degree | `regular_graphs` |
| Abstract: the disorder does not average out, for the variance over the root and the disorder | `not_self_averaging` |

## What is assumed

No step of this paper is assumed. The theorems take results of other papers as named hypotheses. Each one is stated in full in Lean, with the place in its source.

- **Theorem 2.1** has no such hypothesis.
- **Theorem 3.1** has six: Theorem 1.1, Lemma 2.2, Definition 5.2 (existence and uniqueness of the solutions that it names) and Proposition 6.1 of H.-B. Chen, F.-H. Ho and V. Issa, *A formula for the free energy of non-convex vector spin glasses* (arXiv:2610.18744v1), and Theorem 2.2 and Proposition B.1 of H.-B. Chen and J. Xia, *Hamilton–Jacobi equations from mean-field spin glasses* (arXiv:2201.12732v5). **Proposition 3.2** has three of them: Lemma 2.2, Definition 5.2 and Proposition 6.1 of the first paper.
- **`step_limits`** has two: Lemma 2.1 and Lemma 2.2 of the first paper. Lemma 2.1 is assumed only here, and only for product measures, equal times and step paths.
- **Theorem 1.1, Proposition 5.1 and the two sentences of the abstract** have the hypothesis `C : Cited`, which collects 13 results:

| Field of `Cited` | Source |
| --- | --- |
| `profilePressure` | D. Goel, *Parisi's replica symmetry breaking proved for fixed-range spin glasses in high dimensions* (Hexagon 2612.03654), Theorem 2.1. **This is a result of the author's own earlier paper and is assumed here.** |
| `parisiFormula`, `activeDerivative`, `scalarIdentities`, `radialIdentity`, `replicaCoefficient`, `sourceSuppression`, `cascadeReconstruction` | P. M. Aronow and P. Lopatto, *Overlap structure of mixed even p-spin models* (arXiv:2609.17442v1), Section 2.1, Lemma B.1, (2.7) to (2.13), Lemma 5.3, Lemma 3.2, Lemma 3.4 and Proposition 7.1 |
| `cascadeRecursion` | P. M. Aronow and P. Lopatto, *The Parisi formula for the Edwards–Anderson model in the high-dimensional limit* (Hexagon 2610.00155v1), Theorem 4.7 |
| `fullSupport`, `solutionStability`, `forwardDensity` | P. Lopatto, *Full replica symmetry breaking in the Sherrington–Kirkpatrick model* (arXiv:2607.11756v4), Theorem 1.1, Proposition 2.1 and Proposition 4.1(a) |
| `dovbyshSudakov` | D. Panchenko, *On the Dovbysh–Sudakov representation result* (arXiv:0905.1524v1), Proposition 1 |

The comment above each of these propositions quotes the source and says where the Lean statement is a special case of it. Three more results of the cited papers are not needed as hypotheses: Theorem 1 of D. Panchenko, *The Parisi ultrametricity conjecture* (arXiv:1112.1003v2), Lemma 2.3 of Lopatto's paper and (4.8) of the second paper of Aronow and Lopatto. The proofs in Lean do without them.

Four parts of the compared conclusions are themselves such results: in `cascade_exists` the uniqueness of the Parisi measure (`parisiFormula`) and the limit of the laws of the arrays (`cascadeReconstruction`), in `absolute_overlap` the support `[0,Q]` (`fullSupport`), and in `step_limits` the bounded supremum (the last part of `CHI_Lemma_2_2`).

## How the statements express the paper

- **Values that Lean fills in.** Lean gives a fixed value to a limit that does not exist, to the integral of a function that is not integrable and to the supremum of an unbounded set of real numbers. That the limit in `cascadeLaw` exists is part of the cited result `CascadeReconstruction`. From it `cascade_exists` deduces the limit in `samplingMean`, for continuous `Φ`. The supremum that defines `Phi` is finite at `(0, 0)`, the value in the Parisi functional, by a proof in the library (`GapPhi.lean`). At other points the compared statements use `Phi` only inside the cited results. The free energy `F_N(t, q)` and `φ_ν(q)` for a general path `q` are limits over step paths. That these limits exist is `step_limits`: it is proved, given Lemmas 2.1 and 2.2 of Chen, Ho and Issa, for `t ≥ 0`, integrable paths `q` of the cone and every law `ν` on the support of `λ`. So `freeEnergy` and `phi` are the continuous extensions of the paper. That the supremum in `φ_ν` on a step path is bounded is taken from Lemma 2.2 of Chen, Ho and Issa and its proof, see the fourth part of `step_limits`. The integrals in the recursions behind `F_N` and `φ_ν`, over the spins, the Gaussian increments and the disorder, exist under the stated assumptions, for `F_N` at almost every disorder, because the spins are bounded and the fields are Gaussian. This is elementary, and Lean does not state it separately. `pathEnergy`, `secondMoment` and `compressSq` are integrals. The compared theorems use them only for bounded paths, for laws on the closed unit ball and for differences of square-integrable paths, where these integrals exist.

- **The system.** A `Network` is a finite nonempty set of sites `0, …, n - 1` with a symmetric matrix `S` with nonnegative entries and row sums one. `energy β N g σ` is `β ∑_{x<y} √S_xy g_xy σ_x σ_y`. The noise `g` has one standard Gaussian for each ordered pair of sites, and the energy uses only the pairs `x < y`. `gibbsLaw` is the Gibbs measure for given noise and `replicas` the law of infinitely many independent samples from it. `diffuse` says that the largest entry of `S` tends to zero along the sequence.
- **The arrays.** `Arr` is the compact product of the intervals `[-1,1]` over the pairs `a < b`. `localArray N x` is the array `R_x`, and `samplingLaw` is its conditional law `𝒬_x` for given noise. The labels of the samples begin with `0`, so sample `a` of the paper has the label `a - 1`.
- **Convergence.** Convergence in law is tested by all real continuous functions. They are bounded, because `Arr` and the space of probability laws on it are compact. `arrayMean` and `lawMean` are the expectations of such functions at given sites, in the same samples and the same noise.
- **The Parisi measure.** `Phi β ν t x` is the solution of the Parisi equation, defined as the limit over dyadic grids of the exact solutions for step functions. `parisi` is the Parisi functional. `IsParisiMeasure β μ` says that `μ` minimizes it over all probabilities on `[0,1]`. `cascade_exists` says that there is exactly one minimizer for every `β > 0`.
- **The cascade.** For a measure with finitely many levels the Ruelle cascade is built on a tree, with Poisson points on the edges (`FiniteLevels`). `cascadeLaw μ` is the limit of the laws of the arrays as the measures tend weakly to `μ`, and `samplingMean μ Φ` is, for continuous `Φ`, the limit of the means of `Φ` at the random sampling law. `signedLaw μ` is the law of `R_*`, with independent uniform signs. `cascade_exists` says that these limits exist and that `cascadeLaw` gives the cascade itself for finitely many levels.
- **Walks.** `Walks N D w` is a condition on the law `w` of a list of `s` sites: given a uniform root, the law of each site is at most the sum of the laws of the `S`-walk from the root at the times `0, …, D`. All sites that such walks reach by at most `D` steps satisfy it, however the walks depend on each other. The choice does not look at the noise or the samples.
- **Tori.** `torus d L` is `(ℤ/Lℤ)^d` with `L ≥ 3` and `S_xy = 1/(2d)` on each edge. `Near N D x` says that the mutual graph distances of the sites are at most `D`. In `torus_sites` the bound `d₀` depends on the test function, the error `ε`, `β`, the number of sites and `D`, and not on `L` or the sites.
- **The variance.** `VarianceTest μ f` says that `f` is a bounded Borel function on the real line whose restriction to `[0,1]` is continuous at `μ`-almost every point.
- **Theorem 2.1.** The spin law `ν` has finite support (`FiniteLaw`). A step path is a list of increasing times and values (`Grid` with `Grid.Valid`), and `stepValue` is `ψ_ν` on it, with an infimum over all fields that the theorem proves to be attained. The theorem gives one functional `ψ` and one slope `p` with all the stated properties, and says that `ψ` is the only `L¹`-continuous extension. The lower bound (2.3) is stated for two paths with trace at most `b`, with the constant `modulus R b` and the positive root `W` of the covariance.
- **Theorem 3.1 and Proposition 3.2.** `CovarianceAssumptions` are the assumptions on `ξ` and on the Gaussian Hamiltonians. The supremum and the infimum in (3.1) are taken in the extended reals, and the theorem says that the value is finite. The free energy is the self-overlap-corrected enriched one, with the sign of Chen, Ho and Issa: `-1/N` times the mean of the logarithm of the partition function, for the Hamiltonian `√(2t) X_N`. The Gaussian increments have twice the increments of `q` as covariance, and `siteTerminal` subtracts `t N ξ(R(σ,σ))` and the terminal self-energy. It and `φ_ν` are extended from step paths by continuity. `single_maximum` gives, at every square-integrable increasing path of positive semidefinite matrices, the gradient of (3.2), which is unique almost everywhere among the square-integrable fields of symmetric matrices, the maximum (3.3) and a maximizer that satisfies (3.4) and the bound on `y - q`.
- **Proposition 5.1.** For a nonempty set `A` of pairs of configurations `pressureOn β N A` is the restricted pressure of two replicas in the same noise, and `sqNorm N v` is the mean of `v_x²` over the sites. The errors are written with one tolerance `ε` and a bound `b` on the entries of the matrices, which depends only on `β`, `ε` and the number of parts. That the profile `r` consists of bin averages of `z` is not stated. That its mean over each part agrees with the mean of `z` is stated.

## Not in this form

- **Proposition 4.1** is proved as `affine_bound`, from the 13 results in `Cited`, in the form that Section 5 uses: for two Ising spins at each site, the counting measure, the ordinary pressure and one additional matrix. Not stated is that each law $\nu_x$ is the empirical spin law of one of boundedly many bins. Lean states that over each part of the given partition the mean of $\nu_x$ is the empirical spin law of this part. The general finite set of spins, positive weights, more than one additional matrix, and the remark after the proposition on the pressure of a union of classes are not formalized.
- **Section 2:** the remarks on spins of zero prescribed mass and on positive weights in place of the counting measure are not formalized.
- **Lemmas 5.2 and 5.3** are proved, from the 13 results in `Cited`, in the form that the proof needs, of Lemma 5.2 the statements on $t(v)$ for a limit of step approximations, not those on $\Gamma$ for the Parisi measure itself. `CLAIM_MAP.tsv` says what differs.
- **Section 1.2** (what is new) and the remarks on other papers are not formalized.

`CLAIM_MAP.tsv` lists the lemmas of Section 5 and the steps of Section 6.

## Files of public libraries

The folders `OAI/` (23 files) and `CslibFrontier/` (5 files) come from public libraries. See `THIRD_PARTY.md`.
