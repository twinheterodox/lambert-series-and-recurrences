# The alternating sum of reciprocal Fibonacci cubes is irrational

[twinheterodox, Hexagon 2611.00613v1](https://hexagonmath.org/2611.00613v1) ·
[Paper](../output/pdf/alternating-lucas-cubes.pdf) ·
[Statements](Challenge.lean) · [Proofs](AlternatingLucas.lean)

For integers $P,Q$, put $U_0=0$, $U_1=1$ and
$U_{n+2}=P U_{n+1}-Q U_n$. The allowed pairs have either $Q=-1$ and
$P\ge 1$, or $Q=1$ and $P\ge 3$. The project proves that

$$\sum_{n=1}^\infty \frac{(-1)^{n-1}}{U_{kn}^3}$$

is irrational for every positive integer $k$. The sign alternates with
the position in the subsequence, including when $k$ is even.

| Result | Specialization | Theorem in `AlternatingLucas` |
| --- | --- | --- |
| Theorem 1.1 | $k=1$ | `alternating_cubes` |
| Corollary 1.2 | All positive strides | `alternating_strides` |
| Fibonacci series | $P=1$, $Q=-1$, $k=1$ | `fibonacci_cubes` with Mathlib's `Nat.fib` |

## Proof

The [recurrence conversion](AlternatingLucas.lean) identifies the paper's
parameters with $a=P$ and $E=-Q$ in the proof library. The
[signed moment identity](LucasU/Main.lean) uses the negative inverse of
the larger root. The [norm argument](LucasU/Final.lean) combines the
two real embeddings with [integrality](LucasU/Denom/Integrality.lean)
and [nonvanishing](LucasU/NonVan/Nonvanishing.lean).
The [stride identity](LucasU/Stride.lean) reduces the subsequence to a
new admissible recurrence and a nonzero integer factor.

The proof uses [divided differences](LucasU/Conj/DivDiff.lean) for the
conjugate estimate. The [denominator bound](LucasU/Cost/CostBound.lean)
uses the sufficient coefficient $121/100<11/9$. The sharper coefficient
$4393/3675$ in the paper is outside the formalized claims.

## Reproduce the check

With Lean 4.36.0, run the following in this directory.

```sh
lake exe cache get
sh compare.sh
```

The [script](compare.sh) builds and exports the independent statements
and the proofs. [Comparator](comparator.json) checks the three theorems
with only `propext`, `Classical.choice` and `Quot.sound` permitted.
Only the statement templates in `Challenge.lean` contain placeholders.

The signed argument adapts [Shawn Krisman's Lean proof for ordinary
reciprocal cubes](https://github.com/telaviv/lucas-zeta3-irrationality/tree/daf7bd64b7b9c08c35d9e65e00d221a439770797).
The estimates now allow either sign of the small unit. In earlier
positive-unit formulas in the module comments, the size parameter for
the signed argument is the absolute value of that unit.

[Formalization metadata](formalization.yaml) · [Attribution](NOTICE) ·
[Apache License 2.0](LICENSE)
