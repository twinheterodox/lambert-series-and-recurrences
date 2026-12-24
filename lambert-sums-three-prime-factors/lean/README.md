# Every infinite Lambert subseries with at most three prime factors per exponent is irrational

[Hexagon 2612.01341v1](https://hexagonmath.org/2612.01341v1) · [Paper](../output/pdf/lambert-sums-three-prime-factors.pdf) · [Statements](LambertThreeChallenge.lean) · [Proofs](LambertThree/Exceptions.lean)

For an integer base $b \ge 2$ and an infinite set $E$ of positive integers, Lean proves that

$$
\sum_{n\in E} \frac{1}{b^n-1}
$$

is irrational whenever only finitely many exponents have more than three prime factors. The count includes repetitions. For example, the list of prime factors of $12$ is $[2,2,3]$, so $12$ needs no exception.

| Result | Theorem in `LambertThree` | Proof |
| --- | --- | --- |
| At most three factors throughout | `bounded` | [Separate the two cases for the reciprocal sum](LambertThree/Infinite.lean) |
| Theorem 1 | `main` | [Remove finitely many exceptional exponents](LambertThree/Exceptions.lean) |
| Corollary 1 | `counter` | [Show that a rational sum at base two requires infinitely many exceptions](LambertThree/Exceptions.lean) |
| Semiprimes, triple products and other fixed counts up to three | `fixedLength` | [Specialize the uniform bound](LambertThree/Exceptions.lean) |

## Proof guide

[The main proof](LambertThree/Exceptions.lean) removes the exceptional terms using the [sparse Lambert theorem](../../sparse-lambert-sums/lean/README.md). Removing finitely many terms changes the sum by a rational number. The same theorem proves irrationality directly if the sum of the reciprocals of the selected exponents converges.

When that reciprocal sum diverges, the formal proof extends the [prime-pair construction](../../arbitrary-prime-pair-subseries/lean/README.md) to three arrays of composite denominators. This gives an alternative to the Green–Tao and sieve arguments in the manuscript.

1. [Three](LambertThree/Three.lean) splits the selected divisor count using three pairwise coprime divisors. An exponent that meets all three has used its entire allowance of prime factors.
2. [Frame](LambertThree/Frame.lean) combines the first two arrays with a third. [Reflection](LambertThree/Reflection.lean) and [Obstruction](LambertThree/Obstruction.lean) bound the number of records needed to store the initial coefficients modulo a power of the base.
3. [Center](LambertThree/Center.lean), [Retest](LambertThree/Retest.lean) and [Marks](LambertThree/Marks.lean) select sets of primes for the rows. They permit a common set of at most two primes and limit the contribution of other divisors.
4. [Sample](LambertThree/Sample.lean) combines congruences with an average over shifts. [Readback](LambertThree/Readback.lean) shows that each assigned bit puts a scaled tail within a quarter of either zero or one half.
5. [Record](LambertThree/Record.lean) forces two different bit assignments to give the same record. If the sum were rational, clearing its denominator would make the difference of the corresponding tails an integer. The two disjoint intervals for a differing bit rule this out. [Dense](LambertThree/Dense.lean) and [Infinite](LambertThree/Infinite.lean) establish the required bounds.

The [finite checks](../checks/README.md) illustrate the manuscript argument. They run separately from the Lean proof.

## Reproduction

Use the complete repository so Lake can resolve all five sibling projects. Run these commands from this directory with Lean and Mathlib 4.36.0.

```sh
lake exe cache get
lake --wfail build LambertThree LambertThreeSolution
./compare.sh
```

The last command requires LeanExport and Comparator. It exports the Challenge and Solution separately and compares the [four target statements](comparator.json). Only the Challenge contains placeholders. All four proofs use only propositional extensionality, classical choice and quotient soundness. The [Lake manifest](lake-manifest.json) pins the external Git dependencies. To reproduce the Palomar check, use the [verified repository commit](https://github.com/twinheterodox/lambert-series-and-recurrences/tree/1cf7ba7a998c80a95e46919a019020972c28cb97) for this project and all five sibling directories listed as path dependencies. Keep their relative paths intact. The links in `related_formalizations` in the [metadata](formalization.yaml) identify earlier work.
