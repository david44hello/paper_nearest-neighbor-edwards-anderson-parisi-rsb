# Parisi's Replica Symmetry Breaking Holds for Nearest-Neighbor Edwards-Anderson (1975) Spin Glasses in High Dimension

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (2026-12-24)  
**Permanent record:** https://mathpreprints.org/JSNEZ.IQYWH  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25587361  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25433543

## Abstract

We determine the local equilibrium state structure of the nearest-neighbor Edwards–Anderson Ising spin glass in high dimension. For independent Gaussian bonds of variance 1/(2d) on the d-dimensional torus of side length L ≥ 3, at zero field and every fixed inverse temperature β > 1, the joint overlap arrays averaged over the neighbors of finitely many sites at bounded separations converge to one signed Sherrington–Kirkpatrick Ruelle probability cascade. The convergence holds for the unperturbed Gibbs measures uniformly in the side length, allowing the thermodynamic limit first. The limiting local law exhibits full replica symmetry breaking, ultrametricity of absolute overlaps, non-self-averaging and the Ghirlanda–Guerra identities for the absolute value of a new overlap given the signed array of earlier overlaps. The same local law holds at a uniform root for every symmetric stochastic variance matrix with vanishing maximum entry, including all regular graphs of diverging degree. The main estimate bounds the pressure cost of spatial variation of the overlap even for indefinite interaction matrices. We prove quantitative convexity of the one-site Parisi recursion at fixed terminal spin distribution. This also converts the Hamilton–Jacobi characterization of the limiting self-overlap-corrected free energy of mean-field vector spin glasses with nonconvex interactions into a minimum over spin distributions of an entropy cost plus an attained maximum over a single matrix path.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_nearest-neighbor-edwards-anderson-parisi-rsb/tree/main/lean (the main theorems are checked with lake comparator using nanoda 0.4.32). Theorems 1.1, 2.1 and 3.1 and Propositions 3.2 and 5.1 are proved in Lean, with no step of this paper assumed. Theorem 2.1 uses no result of others. The others are proved from results of other papers, passed as theorem inputs (not proved in this package, and not custom Lean axioms). Theorem 1.1 and Proposition 5.1 take thirteen as hypotheses: seven of Aronow and Lopatto (arXiv:2609.17442v1), one of another paper of these two authors (Hexagon 2610.00155v1), three of Lopatto (arXiv:2607.11756v4), one of Panchenko (arXiv:0905.1524v1), and Theorem 2.1 of an earlier paper of the author (Hexagon 2612.03654). That the Parisi measure μ has the support [0,Q] with 0 < Q < 1 is itself one of the results of Lopatto. Theorem 3.1 uses four results of Chen, Ho and Issa (arXiv:2610.18744v1) and two of Chen and Xia (arXiv:2201.12732v5), and Proposition 3.2 three of those of Chen, Ho and Issa. For a general path, Lean defines the enriched free energy and the one-site functional φ_ν of Section 3 as limits over step paths. That these limits exist is proved from Lemmas 2.1 and 2.2 of Chen, Ho and Issa, passed as hypotheses. Proposition 4.1 and Lemmas 5.2 and 5.3 are proved in the form that the proofs need, with the same thirteen hypotheses. Not formalized: Proposition 4.1 as printed (Lean has the case of two Ising spins with counting measure, in the form that Section 5 needs), the remark after it on unions of classes, the statements on Γ in Lemma 5.2 (Lean proves those on t(v), for a limit of step approximations), two remarks in Section 2, and that the profile r in Proposition 5.1 consists of bin averages.

Theorem numbers as in version 2 of the paper.

Palomar entry: https://palomar-registry.org/entry?id=PALOMAR-2026-12-24-000269&version=1

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_nearest-neighbor-edwards-anderson-parisi-rsb/

## Contents

- `paper/nearest_neighbor_edwards_anderson_parisi_rsb_v2.pdf`: the paper (v2, 30 pages).
- `paper/nearest_neighbor_edwards_anderson_parisi_rsb_v2.tex`: its LaTeX source.
- `lean/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now, and for the files of other public libraries in `lean/` their authors, see `NOTICE`. Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-24 05:54:10 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981402** (`2026-12-24 06:27:04 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
