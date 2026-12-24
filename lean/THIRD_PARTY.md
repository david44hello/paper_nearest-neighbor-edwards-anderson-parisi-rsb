# Files from public libraries

Two folders hold files of public Lean libraries. Both are licensed under the Apache License 2.0 (`LICENSE`). The copyright notices in the files are kept, and `NOTICE` in the main folder repeats them. The first lines of each file name its source and what was changed.

| Folder | Files | Source |
| --- | --- | --- |
| `OAI/` | 23 | [openai/math](https://github.com/openai/math), commit `25d68c071b4859f800ddbe07a3d51f37830104d2` |
| `CslibFrontier/` | 5 | [cslib-frontier](https://github.com/cslib-community/cslib-frontier), commit `07d139383dedbc22eaa72205db04942234fd0adc` |

## What they are used for

- **`OAI/Analysis/KLS/`** has the Poincaré inequality for log-concave measures with a regular potential, by way of the Prékopa–Leindler and Brascamp–Lieb inequalities. It is used in the proof of Theorem 2.1.
- **`OAI/Probability/SphericalField/Positivity/`** has facts on exchangeable overlap arrays that satisfy the Ghirlanda–Guerra identities. It is used in the proof of Proposition 4.1.
- **`CslibFrontier/`** proves that polynomials are dense in `L²` of the standard Gaussian measure. It is used in the proof of Theorem 2.1.

## What was changed

- **`OAI/`:** only the header with the imports of each file. No statement and no proof is changed.
- **`CslibFrontier/`:** `Init.lean` imports only `Mathlib.Init`. One line of a proof in `PolynomialDense.lean` is changed. Two lemmas that are not used here are left out of `Multivariate.lean`. The other two files are as in the source.

[Mathlib](https://github.com/leanprover-community/mathlib4) v4.35.0 is a dependency. None of its files is copied here.
