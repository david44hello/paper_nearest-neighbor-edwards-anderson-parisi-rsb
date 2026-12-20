# Spin glasses in Lean 4

[Return to the repository overview](../README.md).

The library proves the two-spin path contraction and norm identity and identifies the range of a finite spin covariance. It also proves deductions about the local overlap law and the vector variational formula. Applying those deductions to the spin glass models still requires the analytic and probabilistic inputs described in the [reading guide](WHAT_TO_READ.md).

## How to verify

Install Lean through elan. Use Bash and Python 3. From this directory run

```bash
bash scripts/check.sh
```

The script verifies the statement hashes, checks the proof sources, builds the library and comparison files, and validates the axiom reports. A successful run ends with

```text
Checked 28 comparison targets and 290 supporting declarations against the three permitted axioms.
```

For the separate comparison commands, see [Verification](WHAT_TO_READ.md#verification).

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0. See LICENSE.
