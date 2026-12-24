# Parisi's Replica Symmetry Breaking Holds for Nearest-Neighbor Edwards–Anderson (1975) Spin Glasses in High Dimension

Lean 4 proofs of the main theorems of the paper with this title by Dave Goel ([doi:10.5281/zenodo.25433543](https://doi.org/10.5281/zenodo.25433543)). No step of the paper is assumed. Results of other papers are named hypotheses.

The Edwards–Anderson model puts a spin $`\pm1`$ on each site and an independent centered Gaussian coupling on each bond. The paper takes a symmetric matrix $`S`$ with nonnegative entries and row sums one, for example $`S_{xy} = 1/(2d)`$ for neighbors on the torus $`(\mathbb{Z}/L\mathbb{Z})^d`$, and the Gibbs measure with the weights $`\exp(\beta \sum_{x<y} \sqrt{S_{xy}}\, g_{xy} \sigma_x \sigma_y)`$. It studies the array of the local overlaps $`R_x^{ab} = \sum_y S_{xy} \sigma_y^a \sigma_y^b`$ of independent samples $`\sigma^1, \sigma^2, \dots`$ in the same disorder, at zero field and at a fixed $`\beta > 1`$.

## What is compared

`lean/RegistryChallenge.lean` has the definitions, 18 theorems and seven short lemmas that the definitions need. It imports Mathlib only. The library in `lean/SpinGlass/` proves the theorems, and `lean/RegistrySolution.lean` makes them visible.

1. **Theorem 1.1** (ten statements). Let the largest entry of $`S`$ tend to zero. Then the local overlap array at a uniform root converges in law to one array $`R_*`$, the signed Ruelle probability cascade of the Sherrington–Kirkpatrick model, and its random sampling law converges too. Sites that are reached by a bounded number of steps see the same limit. On the torus this holds at deterministic sites at bounded mutual distances as $`d \to \infty`$, uniformly in the side length $`L \ge 3`$. The absolute overlaps in the limit have a law with support $`[0,Q]`$, $`0 < Q < 1`$, they are ultrametric, and they satisfy the formula of the paper for a new overlap given the earlier ones. For a bounded Borel function $`f`$ that is continuous almost everywhere for the Parisi measure, the variance, over the root and the disorder, of the mean of $`f(|R^{12}|)`$ over two samples tends to one third of the variance of $`f`$ under this measure. On the torus this holds as $`d \to \infty`$ at a fixed root, over the disorder alone.
2. **Theorem 2.1** (two statements). The one-site functional $`\psi_\nu`$ at a fixed spin distribution with finite support extends continuously to integrable increasing paths of positive semidefinite matrices. On square-integrable paths it is convex and the quadratic remainder has an explicit upper bound, for paths with bounded trace also an explicit lower bound.
3. **Theorem 3.1** and **Proposition 3.2.** For mean-field vector spin glasses with spins in the closed unit ball and a covariance function $`\xi`$ that satisfies the assumptions of the paper and need not be convex, for every $`t \ge 0`$ and every square-integrable increasing path of positive semidefinite matrices, the limit of the self-overlap-corrected enriched free energy (minus the mean log partition function per site) is a minimum over spin distributions of an entropy plus a Hopf formula, and this formula is an attained maximum over a single path. The free energy and the one-site functional $`\varphi_\nu`$ in these statements are limits over step paths. A separate theorem, `step_limits`, says that these limits exist for $`t \ge 0`$ and integrable paths.
4. **Three sentences of the abstract:** regular graphs of diverging degree, the disorder that does not average out if the largest entry of $`S`$ tends to zero, and the pair estimate (Proposition 5.1) for small entries of $`S`$.

## What is assumed

Theorem 2.1 has no hypothesis from another paper. Theorem 3.1 has six, results of Chen, Ho and Issa and of Chen and Xia, and Proposition 3.2 has three of them. The theorem that the limits over step paths exist has two, Lemmas 2.1 and 2.2 of Chen, Ho and Issa. Theorem 1.1 and the three sentences of the abstract have 13, results of Aronow and Lopatto, Lopatto, Panchenko, and Goel. The last one, Theorem 2.1 of [Hexagon 2612.03654](https://hexagonmath.org/2612.03654), is a result of the author's own earlier paper and is assumed here. Each hypothesis is written out in Lean with its source.

The guide in the [`lean` folder](lean/README.md) lists all of them, explains the definitions and says what is not formalized.

## Check it

```bash
cd lean
./scripts/check.sh
```

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `LICENSE`. The folders `lean/OAI/` and `lean/CslibFrontier/` hold files of public libraries under the same license; see `NOTICE`.
