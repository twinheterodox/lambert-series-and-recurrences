# Linear independence of Lambert sums for arbitrary disjoint sets of primes

For any integer base $b\ge 2$ and finitely many disjoint infinite sets of primes, prescribe the number of distinct prime factors to take from each set. Sum $1/(b^m-1)$ over the resulting products $m$. The sums for all nonzero count vectors and 1 are linearly independent over the rationals. In particular, at base two the mixed prime-pair sum is irrational for any two disjoint infinite prime sets. The theorem removes the common growth condition from [the earlier prime-class result](https://hexagonmath.org/2612.01085v1).

[Read the paper](output/pdf/arbitrary-prime-classes.pdf) · [LaTeX source](paper/arbitrary-prime-classes.tex) · [Download the verification archive](output/pdf/arbitrary-prime-classes-checks.zip)

## Reproduce the finite checks

From this directory, or from the root of the extracted verification archive, run the following command with Python 3.9 or later. The program uses only the standard library.

```sh
python3 checks/verify.py
```

Compare the output with [checks/expected-output.txt](checks/expected-output.txt). The program tests the divisor counts, the signed-array cancellations and retained-depth projections, and finite examples of the congruences used in the proof.

The December 11, 2026 independent audit checked Theorem 1 and Corollaries 2 and 3 in the eleven-page draft. The current twelve-page version incorporates two proof simplifications from the audit. It received targeted checks, and the verification program reproduced the recorded output from an extracted archive.

Project-owned material is available under the [Apache License, Version 2.0](../LICENSE).
