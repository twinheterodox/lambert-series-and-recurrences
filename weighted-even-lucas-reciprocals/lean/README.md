# A weighted reciprocal Lucas sum lies outside ℚ(√5)

[Hexagon 2611.00639v1](https://hexagonmath.org/2611.00639v1) · [Paper](../output/pdf/weighted-even-lucas-reciprocals.pdf) · [Independent statements](WeightedLucasChallenge.lean)

With $L_0=2$, $L_1=1$ and $L_{n+2}=L_{n+1}+L_n$, the result includes

$$
\sum_{n\ge1}\frac{n}{L_{2an}}\notin\mathbb Q(\sqrt{5})
\qquad(a\ge1).
$$

| Paper | Declaration in `WeightedLucas` | Conclusion |
| --- | --- | --- |
| Theorem 1 | [`exclusion`](WeightedLucas/Theorem.lean) | For a real algebraic integer $b>1$ whose other conjugates have modulus at most one, $\sum_{n\ge1}n/(b^n+b^{-n})$ lies outside $\mathbb Q(b)$. |
| Corollary 2 | [`all_strides`](WeightedLucas/Strides.lean) | The weighted Lucas sum lies outside $\mathbb Q(\sqrt{5})$ for every positive integer stride. |

[Basic](WeightedLucas/Basic.lean) defines the Lucas numbers by their recurrence. Both series start at $n=1$ through an index shift. [Lucas](WeightedLucas/Lucas.lean) proves Binet’s identity, the conjugate bound and the field inclusion using the Fibonacci numbers.

## Proof guide

1. [Specialize](WeightedLucas/Specialize.lean) and [Integral](WeightedLucas/Integral.lean) turn the cyclotomic divisibility and integer-base results from [QCatalan](QCatalan/Main.lean) into a polynomial valid simultaneously for all complex bases of modulus greater than one.
2. [Tail](WeightedLucas/Tail.lean) accounts for the sign change on removing an odd node. [Decay](WeightedLucas/Decay.lean) uses double roots at odd nodes. [Nonvanishing](WeightedLucas/Nonvanishing.lean) uses interpolation and the first nonzero shifted moment to rule out an eventually singular sequence.
3. [Cost](WeightedLucas/Cost.lean) uses the conservative cyclotomic coefficient $115552/99225$. The margin $7/6-115552/99225=421/198450$ is positive. [Disk](WeightedLucas/Disk.lean) applies the maximum modulus principle at fixed radii above one. [Theorem](WeightedLucas/Theorem.lean) compares the product over embeddings with a nonzero integer norm.

The proof covers both headline statements. The sharper quantitative estimates and the separate series identity with the odd Lucas squares are outside its scope.

## Verification

Clone the full repository to retain the [relative Lake dependency](../../algebraic-base-lambert-values/lean/). From `weighted-even-lucas-reciprocals/lean` with Lean 4.36.0 run

```sh
lake exe cache get
lake build WeightedLucasSolution
sh compare.sh
```

[compare.sh](compare.sh) builds the Challenge and [Solution](WeightedLucasSolution.lean) separately and runs Comparator. Only the Challenge has proof placeholders. The [configuration](comparator.json) permits only `propext`, `Classical.choice` and `Quot.sound`.

[Metadata](formalization.yaml) · [Apache License 2.0](LICENSE) · [Attribution](NOTICE) · [Upstream provenance](UPSTREAM-NOTICE.md)
