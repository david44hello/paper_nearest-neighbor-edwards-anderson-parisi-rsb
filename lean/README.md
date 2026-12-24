<!-- LIVE-LINKS-START -->
**Checked by three separate proof checkers: Lean 4, nanoda and con-ron. Statements compared with Comparator. Registered on Palomar: [PALOMAR-2026-12-24-000269](https://palomar-registry.org/entry?id=PALOMAR-2026-12-24-000269&version=1).**

The formalized main theorems are proved, given cited theorems from the literature (cited inputs and scope exceptions listed below; zero custom Lean axioms).

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 | every step of the proofs is correct | passed |
| nanoda and con-ron | two other proof checkers, written independently, agree with Lean | passed |
| Comparator | the theorems that are proved are exactly the ones we state | passed |
| Palomar | a public registry of Lean proofs, which ran these checks again | registered December 24, 2026 |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_nearest-neighbor-edwards-anderson-parisi-rsb/
<!-- LIVE-LINKS-END -->

# Nearest-neighbor Edwards–Anderson spin glasses in high dimension: Lean 4 proofs

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_nearest-neighbor-edwards-anderson-parisi-rsb).

This folder proves the main theorems of the paper in Lean 4: Theorem 1.1 on the local overlap law, Theorem 2.1 on the convexity of the one-site functional, Theorem 3.1 with Proposition 3.2 on mean-field vector spin glasses, and Proposition 5.1.

No step of the paper is assumed. Results of other papers are named hypotheses: 13 for Theorem 1.1 and Proposition 5.1, one of them from an earlier paper of the same author, six for Theorem 3.1, three of these for Proposition 3.2, and none for Theorem 2.1. The theorem `step_limits` says that the limits which define the free energy and `φ_ν` in Theorem 3.1 exist. It has two hypotheses, Lemmas 2.1 and 2.2 of Chen, Ho and Issa.

The library consists of 325 files written for this paper, in `SpinGlass`, and of 28 files from two public libraries, in `OAI` and `CslibFrontier`. [THIRD_PARTY.md](THIRD_PARTY.md) names the sources and the changes.

[WHAT_TO_READ.md](WHAT_TO_READ.md) explains the statements, the definitions and the hypotheses. [CLAIM_MAP.tsv](CLAIM_MAP.tsv) lists the results of the paper one by one.

`RegistryChallenge.lean` is the one file with open proofs. It states the 18 compared theorems and seven short lemmas that the definitions need, with all definitions, for an independent check with `lake comparator`.

## How to verify

Install `elan`. It reads the Lean version from `lean-toolchain`. Then run in this folder:

```bash
./scripts/check.sh
```

The last line is `PASS Build, source scan and mapped declaration audit.` The library has about 350 files with 103,000 lines, so the first build takes about 30 minutes on 16 processors.

Every compared theorem uses only Lean's three standard axioms `propext`, `Classical.choice` and `Quot.sound`. To print them, run `lake env lean PrintAxioms.lean`.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see LICENSE. For the folders `OAI/` and `CslibFrontier/` see `NOTICE` in the main folder.
