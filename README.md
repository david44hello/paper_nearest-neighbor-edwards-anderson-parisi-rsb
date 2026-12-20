# Parisi's Replica Symmetry Breaking Holds for Nearest-Neighbor Edwards–Anderson (1975) Spin Glasses in High Dimension

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (December 20, 2026 UTC)  
**Preprint:** [Zenodo (`v1`): 10.5281/zenodo.25433544](https://doi.org/10.5281/zenodo.25433544) · [Zenodo (latest version): 10.5281/zenodo.25433543](https://doi.org/10.5281/zenodo.25433543)  
**Lean 4 formalization (`v1`):** https://github.com/david44hello/paper_nearest-neighbor-edwards-anderson-parisi-rsb/tree/v1/lean

[Read the v1 paper](paper/nearest_neighbor_edwards_anderson_parisi_rsb_v1.pdf) · [v1 LaTeX source](paper/nearest_neighbor_edwards_anderson_parisi_rsb_v1.tex)

## Abstract

We determine the local equilibrium state structure of the nearest-neighbor Edwards–Anderson Ising spin glass in high dimension. For independent Gaussian bonds of variance 1/(2d) on the d-dimensional torus of side length L ≥ 3, at zero field and every fixed inverse temperature β > 1, the joint overlap arrays averaged over the neighbors of finitely many sites at bounded separations converge to one signed Sherrington–Kirkpatrick Ruelle probability cascade. The convergence holds for the unperturbed Gibbs measures uniformly in the side length, allowing the thermodynamic limit first. The limiting local law exhibits full replica symmetry breaking, ultrametricity of absolute overlaps, non-self-averaging and the Ghirlanda–Guerra identities for the absolute value of a new overlap given the signed array of earlier overlaps. The same local law holds at a uniform root for every symmetric stochastic variance matrix with vanishing maximum entry, including all regular graphs of diverging degree. The main estimate bounds the pressure cost of spatial variation of the overlap even for indefinite interaction matrices. We prove quantitative convexity of the one-site Parisi recursion at fixed terminal spin distribution. This also converts the Hamilton–Jacobi characterization of the limiting self-overlap-corrected free energy of mean-field vector spin glasses with nonconvex interactions into a minimum over spin distributions of an entropy cost plus an attained maximum over a single matrix path. To the extent permitted by Mathlib, the main results are verified in Lean.

## Lean 4 Formalization

To the extent permitted by Mathlib, the main results are verified in Lean 4 in [`lean/`](lean/) with zero custom axioms (statements checked with `lake comparator` using comparison files inside [`lean/`](lean/), and the full proof export checked separately with standalone `nanoda 0.4.32`; 318 distinct axiom-audited declarations). Of the 28 compared statements, three establish the covariance range and positivity in Theorem 2.1 and the contraction and norm identities in Lemma 5.3 from the stated object data; the other 25 are conditional deductions, including the local overlap and variance laws and the attained variational formula. The comparison covers, cavity and field limits, identification of the scalar law and cascade, and analytic inputs for the one-site recursion and Hamilton–Jacobi evolution remain unproved in Lean for the spin glass models. See [`lean/README.md`](lean/README.md) and [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md) for the exact scope and open inputs.

## Rights

- **Manuscript and LaTeX source (`paper/`):** Copyright © 2026 Dave Goel. All rights reserved.
- **Lean 4 formalization and verification files (`lean/`):** Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE), [`LICENSE-APACHE`](LICENSE-APACHE), and [`NOTICE`](NOTICE).
