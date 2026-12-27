# Prime patterns in rational Lambert sums

[Paper on Hexagon](https://hexagonmath.org/2612.09401v1) · [Statements](PatternsChallenge.lean) · [Solution](PatternsSolution.lean) · [Sources](../sources/README.md)

Fix an integer base $b ≥ 2$. For each exponent in an infinite set $A$, take the reciprocal of $b^d-1$. If the sum is rational, how complicated must membership in $A$ be? The first three results test this by varying primes. The last three use signed coefficients to study linear relations.

## Theorems 1 and 2 and the ordered color rule

All three declarations below **assume** [`Patterns.PrimeProgressions`](Patterns/PrimeStage.lean). For each natural number $n$ there exist natural numbers $a,d$ with $d>0$ such that $a+di$ is prime for all $0 ≤ i < n$. This follows from [Green and Tao, Theorem 1.1, p. 482](https://doi.org/10.4007/annals.2008.167.481). Lean checks the deductions from this explicit hypothesis. The proof takes regularly spaced indices in a longer prime progression and rescales the old residue class by a prime coprime to its modulus. This avoids a separate density hypothesis on primes in that class.

Write $B_θ(k) = ⌈\exp(θ(\log k)^{3/2})⌉$. Take $0 < θ < \sqrt{2/\log 2}$ and $ε>0$. For every sufficiently large integer $k$, the first and third results give a multiplier $1 ≤ a ≤ k^{2+ε}$ under the rationality assumption.

| Paper | Declaration in `Patterns` | What Lean checks |
| --- | --- | --- |
| Theorem 1 | [`prime_patterns`](Patterns/Patterns.lean) | Fix $h$ with $h+Ω(a) ≤ k$ and a family of $B_θ(k)$ distinct subsets of the same size. Every word on that family occurs above every cutoff. One increasing tuple of primes gives all the answers for a word. |
| Consequence of Theorem 1 | [`ordered_colors`](Patterns/Colors.lean) | Every infinite selection by a fixed rule on the list of colors and multiplicities of the distinct primes in increasing order gives an irrational sum. The palette is finite. A color may occur only finitely often. |
| Theorem 2 | [`robust_rank`](Patterns/RankResult.lean) | Fix both divisor layer sizes before the cutoff. Above each cutoff there are coprime squarefree $D,E$ with $Ω(aDE) ≤ k$. The complex rank of the membership table on those layers stays strictly above $B_{θ/2}(k)$ after any changes to at most $B_θ(k)$ entries. |

Here $Ω$ counts factors with multiplicity. A word is the subset of questions whose answer is yes. The prime positions are numbered from zero. The [divisor matrix](Patterns/DivisorMatrix.lean) has entry one exactly when $ade$ belongs to $A$. [Resistance](Patterns/Projection.lean) quantifies over all complex matrices on the same row and column sets and counts unequal entries.

## Theorem 3 and Corollary 4

These results are **proved as stated**, without the prime progression hypothesis.

* [`signed_growth`](Patterns/SignedResult.lean) covers every bounded integer sequence with infinite support and rational sum, including zero. For every $γ>0$ and $(\log 2)γ^2/2 < β < 1$, the conclusion holds for all sufficiently large $K$ and all $X ≥ \exp(\exp K)$. The definitions [`Growing`](Patterns/Growth.lean) and [`Witness`](Patterns/Witness.lean) include the bounds on both factor counts, the small cofactor, a nontrivial squarefree part and every allowed set of forbidden primes.
* [`disjoint_independence`](Patterns/SignedResult.lean) proves linear independence over the rationals of 1 and the sums for disjoint infinite sets. The bound on the number of distinct prime factors may depend on the set.
* [`layer_independence`](Patterns/SignedResult.lean) takes every positive count of distinct prime factors at once, allowing all multiplicities. In [`withOne`](Patterns/Independence.lean), `none` indexes 1 and `some r` indexes the layer with $r+1$ distinct prime factors.

Lean sums over natural numbers. The term at zero contributes zero by the convention for division by zero. The signed series and the indicator series therefore agree with the positive-index conventions of the paper.

## Proof guide

1. [Balanced choices](Patterns/BalancedChoices.lean) and [reflections](Patterns/Mirrors.lean) control the number of early labels. [Prime choices](Patterns/PrimeStage.lean) and [iteration](Patterns/Iterate.lean) construct the rows.
2. [Choosing a point](Patterns/ChoosePoint.lean) puts the required conditions on a common sample. [Distinguishing messages](Patterns/Distinguish.lean) and [the resulting obstruction](Patterns/Transmission.lean) bound the information that the early entries must encode.
3. [The word count](Patterns/WordBound.lean) uses a finite shattering bound. For the rank bound, [interpolation](Patterns/Interpolation.lean) and [polynomial counting](Patterns/PolynomialCount.lean) limit the binary outputs of low-rank factorizations with [edit masks](Patterns/Masks.lean). [Variable counting](Patterns/VariableCount.lean) gives the cost of this representation.
4. For signed sums, [the two scales](Patterns/ScaleStep.lean) and [the witness argument](Patterns/Spread.lean) control cancellation. A finite linear relation on disjoint sets would produce signed coefficients with too few distinct prime factors on their support.

This selection excludes the separate mixed product and tensor conclusions of Proposition 6, the limsup restatement and the examples. The rank argument treats one split of the prime factors. The proofs leave the unrestricted irrationality question open.

## Checking and attribution

With Lean 4.36.0, the pinned dependencies, leanexport and Comparator available, run these commands from this directory.

```sh
lake exe cache get
lake --wfail build PatternsSolution
sh compare.sh
```

[Comparator](comparator.json) checks all six statements against the solution. Only the separate statement file uses proof placeholders. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

We adapted parts of [C. M. Hong’s Lean certificate](https://doi.org/10.5281/zenodo.25645461) under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/), ported them from Lean 4.29 to 4.36 and reorganized the sieve, small radix, tables and witness arguments. The divisor expansion adapts earlier work by twinheterodox. See [NOTICE](NOTICE) for credits and changes, [LICENSE](LICENSE) for the Apache 2.0 terms for new code, and [formalization.yaml](formalization.yaml) for provenance and AI assistance.
