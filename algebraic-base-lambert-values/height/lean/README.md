# A height criterion for irrational weight-three Lambert sums

[Hexagon 2611.00638v1](https://hexagonmath.org/2611.00638v1) · [Paper](../../output/pdf/lambert-height.pdf) · [Independent statements](LambertHeightChallenge.lean)

For a complex algebraic number $b$ with $\lvert b\rvert>1$, put $Z(b)=\sum_{n\ge 1}n^2/(b^n-1)$. Let $M$ be the Mahler measure of its primitive minimal polynomial and let $r$ be one for a real base and two otherwise. The criterion is

$$
\frac{\log M}{r\log\lvert b\rvert}<\frac{352\pi^2}{2889}
\quad\Longrightarrow\quad Z(b)\notin\mathbb Q(b).
$$

| Paper | Declaration in `LambertHeight` | Scope |
| --- | --- | --- |
| Theorem 1.1 | [`exclusion`](LambertHeight/Height.lean) | The general criterion, with an integer polynomial irreducible over the rationals and vanishing at $b$. |
| Corollary 1.2 | [`radical_exclusion`](LambertHeight/Radical.lean) | The real sum at $3+\sqrt{3}$ lies outside $\mathbb Q(\sqrt{3})$. |
| Section 1 | [`family_exclusion`](LambertHeight/Family.lean) | For every integer $m\ge129$ the criterion holds at the larger root of $2x^2-mx+1$. |

The polynomial argument lets the caller supply the primitive minimal polynomial directly. Irreducibility in characteristic zero ensures that each root occurs once. Multiplying the polynomial by a nonzero integer can only make the hypothesis stronger.

## Proof guide

1. The [companion project](../../lean/) supplies the complex series, the auxiliary polynomials and their nonvanishing and disk estimates.
2. [Cost](LambertHeight/Cost.lean) uses a finite sieve to obtain any cubic cost coefficient above $321/(64\pi^2)$. [Sharp](LambertHeight/Sharp.lean) combines this bound with determinant decay.
3. [Polynomial](LambertHeight/Polynomial.lean) bounds the degree after clearing denominators. This upper bound suffices for the argument. The exact leading coefficient in Lemma 4.1 and the full error estimates in Proposition 2.1 are outside the scope of the formalization.
4. [Resultant](LambertHeight/Resultant.lean) gives the integer lower bound. [Places](LambertHeight/Places.lean) and [Rates](LambertHeight/Rates.lean) compare it with the product over conjugates, including the contribution from the leading coefficient.

## Verification

Clone the full repository to retain the [relative Lake dependency](../../lean/). From `algebraic-base-lambert-values/height/lean` with Lean 4.36.0 run

```sh
lake exe cache get
lake build LambertHeightSolution
sh compare.sh
```

[compare.sh](compare.sh) builds the Challenge and [Solution](LambertHeightSolution.lean) separately and runs Comparator. Only the Challenge has proof placeholders. The [configuration](comparator.json) permits only `propext`, `Classical.choice` and `Quot.sound`.

[Formalization metadata](formalization.yaml) · [Apache License 2.0](LICENSE) · [Source attribution and changes](NOTICE)
