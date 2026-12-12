# The weight-three Lambert sum at the golden ratio is irrational

[Hexagon 2611.00623v1](https://hexagonmath.org/2611.00623v1) · [Paper](../output/pdf/algebraic-base-lambert-values.pdf) · [Independent statements](LambertAlgebraicChallenge.lean)

For $|b|>1$ write $Z(b)=\sum_{n\ge1} n^2/(b^n-1)$. At $\varphi=(1+\sqrt{5})/2$ every partial sum lies in $\mathbb Q(\sqrt{5})$. The limit lies outside that field.

| Paper | Lean declaration in `LambertAlgebraic` | Conclusion |
| --- | --- | --- |
| Theorem 1.1 | [`golden_exclusion`](LambertAlgebraic/Golden.lean) | The real sum lies outside $\mathbb Q(\sqrt{5})$. |
| Theorem 1.1 | [`golden_irrational`](LambertAlgebraic/Golden.lean) | The real sum is irrational. |
| Theorem 1.2 | [`exclusion`](LambertAlgebraic/Theorem.lean) | For an algebraic integer $b$ with $\lvert b\rvert>1$, if all conjugates other than $b$ and $\bar b$ lie in the closed unit disk, then $Z(b)\notin\mathbb Q(b)$. |

The definitions in [Basic.lean](LambertAlgebraic/Basic.lean) index both sums from zero by shifting the argument to $n+1$. [Series.lean](LambertAlgebraic/Series.lean) proves convergence for the complex series. The two companion papers have separate statements and are outside this project’s scope.

## Proof guide

1. [Integral.lean](LambertAlgebraic/Integral.lean) constructs the auxiliary polynomials with integer coefficients. The argument uses [denominator clearing](QZeta3/Frozen/Prop41.lean) and specializes at integer bases to remove the apparent pole at zero.
2. [Decay.lean](LambertAlgebraic/Decay.lean) bounds the complex moment determinant using a monic basis with triple roots. [Cost.lean](LambertAlgebraic/Cost.lean) controls the cyclotomic factors. The coefficient $107/192$ suffices because it is smaller than $1/2+1/9$.
3. [Nonvanishing.lean](LambertAlgebraic/Nonvanishing.lean) proves nonvanishing for arbitrarily large sizes. Consecutive singular determinants would yield a common identity by interpolation. The first nonzero shifted moment then bounds the degrees of polynomials with increasingly many distinct roots.
4. [Disk.lean](LambertAlgebraic/Disk.lean) bounds the auxiliary polynomials on every circle of fixed radius $r>1$ and applies the maximum modulus principle. Taking $r$ sufficiently close to one gives the growth bound needed at all remaining conjugates. The proof does not require the sharper quantitative disk estimate in Section 4.
5. [Theorem.lean](LambertAlgebraic/Theorem.lean) compares the product over field embeddings with the nonzero integer norm. [Golden.lean](LambertAlgebraic/Golden.lean) applies the result at the golden ratio.

## Verification

Use Lean 4.36.0 with the Mathlib revision in [lake-manifest.json](lake-manifest.json). From this directory run

```sh
lake exe cache get
lake build LambertAlgebraicSolution
sh compare.sh
```

[compare.sh](compare.sh) builds the separate Challenge and [Solution](LambertAlgebraicSolution.lean), exports both with `leanexport` and runs Comparator. Only the Challenge has proof placeholders. The [configuration](comparator.json) permits only `propext`, `Classical.choice` and `Quot.sound`.

[Formalization metadata](formalization.yaml) · [Apache License 2.0](LICENSE) · [Source attribution and changes](NOTICE)
