# Ordered prime colors

[Paper](../output/pdf/ordered-prime-lambert-sums.pdf) · [Hexagon 2612.01396v1](https://hexagonmath.org/2612.01396v1) · [Statements](PrimeWordsChallenge.lean) · [Proof modules](PrimeWords/) · [Metadata](formalization.yaml)

Comparator verified all 28 statements, including [linear independence of the word family with 1](PrimeWords/Independence.lean) and [joint rationality with a signed series](PrimeWords/JointValues.lean). The applications include consecutive prime pairs, residue classes and the fractional moment bound in Section 1.

The [14 December proof](https://github.com/twinheterodox/lambert-series-and-recurrences/blob/e55fc6afba19da174595af851ea7f69f2c30e57e/ordered-prime-lambert-sums/lean/README.md) covered the signed rows and inclusion–exclusion. The [16 December proof](https://github.com/twinheterodox/lambert-series-and-recurrences/blob/ccb6f0e7ae511351a5a24dac88c8b9b85c39e50a/ordered-prime-lambert-sums/lean/README.md) established both main theorems. In the present proof, [ordered_hasSum](PrimeWords/Rational.lean) uses the hypothesis $b \ge 2$ to prove convergence. The formula `ordered_formula` follows by taking the sum.

## What the statements mean

[Theorem 1](PrimeWords/Independence.lean) indexes the constant 1 by the empty list. Each nonempty list gives one sum. To read its colors, take the prime factors of a squarefree number in increasing order. Uncolored primes cannot occur among them. For example, the lists `[true, false]` and `[false, true]` distinguish the two orders of the odd residue classes modulo four.

[Theorem 2](PrimeWords/JointValues.lean) tests an arbitrary finite rational linear combination together with a signed series. Its coefficient function vanishes outside a locally finite set of composite exponents. Both the integer weights and the number of prime factors with multiplicity are bounded. Rationality forces every word coefficient to vanish and the signed series to have finite support.

## Proof route

[Layers](PrimeWords/Layers.lean) identifies the divisor coefficient with a count of subsequences. A rational relation would give integer tails after denominators are cleared. The proof builds prime blocks with matching counts of short subsequences in [Universal](PrimeWords/Universal.lean), chooses a common sample in [Joint](PrimeWords/Joint.lean) and compares integer tails. [Extract](PrimeWords/Extract.lean) isolates a longest word. If only the signed series remains, local finiteness permits repeated choices of disjoint sets of prime factors.

The proof treats any color type by keeping just the finitely many colors in a proposed relation. In particular, [arithmetic_words](PrimeWords/Residues.lean) includes all 24 permutations of the four nonzero classes modulo five. In the alternating block example, [fractional](PrimeWords/Lower.lean) proves that every bound strictly below the stated lower limit holds eventually for every cutoff and positive real power.

## Statements and proofs

| Lean theorem | Result |
| --- | --- |
| [`combine`](PrimeWords/Rows.lean) | Section 4, combining signed configurations at separated scales |
| [`six`](PrimeWords/Rows.lean) | Section 4, six-row pattern for three projections |
| [`twelve`](PrimeWords/Rows.lean) | Section 4, twelve-row pattern for four consecutive projections |
| [`compressed`](PrimeWords/Rows.lean) | Section 4, compressed construction with 12^g rows up to any depth cap |
| [`isolate`](PrimeWords/Rows.lean) | Section 3, inclusion and exclusion for a binomial expansion |
| [`expansion`](PrimeWords/Expansion.lean) | Section 2, absolutely convergent expansion by divisor sums |
| [`ordered_formula`](PrimeWords/Rational.lean) | Section 1.1, Lambert value indexed by a word for $b \ge 2$ |
| [`layer_digits`](PrimeWords/Layers.lean) | Section 2, the divisor coefficient counts ordered subsequences |
| [`joint_rationality`](PrimeWords/JointValues.lean) | Theorem 2, rationality with an extra weighted series |
| [`independent`](PrimeWords/Independence.lean) | Theorem 1, linear independence including the constant |
| [`adjoin`](PrimeWords/Independence.lean) | Section 1.2, adjoining the weighted series for infinite support |
| [`different_orders`](PrimeWords/Independence.lean) | Section 1.1, differences of distinct nonempty words |
| [`red_blue`](PrimeWords/Independence.lean) | Section 1, interchanging two different colors |
| [`signed_criterion`](PrimeWords/Applications.lean) | Theorem 2, the case of the signed extra series alone |
| [`difference_criterion`](PrimeWords/Applications.lean) | Section 1.2, rationality of the difference of two subseries |
| [`consecutive_adjoin`](PrimeWords/Applications.lean) | Section 1.2, adjoining the sum on consecutive prime pairs |
| [`nontrivial`](PrimeWords/Residues.lean) | Section 1.1, irrationality of a nonzero linear combination |
| [`modulo_four`](PrimeWords/Residues.lean) | Section 1, the difference for the two odd classes modulo four at base two |
| [`arithmetic_words`](PrimeWords/Residues.lean) | Section 1.1, words in reduced residue classes including all orders modulo five |
| [`Example.first`](PrimeWords/Bands.lean) | Section 1.2, minimality of each block endpoint |
| [`Example.mass`](PrimeWords/Bands.lean) | Section 1.2, reciprocal mass of every block |
| [`Example.available`](PrimeWords/Bands.lean) | Section 1.2, existence of the next endpoint |
| [`Example.alternate`](PrimeWords/Families.lean) | Section 1.2, alternating signs on successive families |
| [`Example.active`](PrimeWords/Families.lean) | Section 1.2, the support is the union of the product sets |
| [`Example.sparse`](PrimeWords/Families.lean) | Section 1.2, local finiteness and the bounds on factors and weights |
| [`Example.divergent`](PrimeWords/Families.lean) | Section 1.2, divergence of the reciprocal sum |
| [`Example.with_family`](PrimeWords/Families.lean) | Section 1.2, independence after adjoining the block series |
| [`Example.fractional`](PrimeWords/Lower.lean) | Section 1.2, uniform lower bound for the fractional moments |

The proof imports CoprimeSums.Bands and CoprimeSums.Density from the companion project in this repository for the sieve estimates. See the [pinned source](https://github.com/twinheterodox/lambert-series-and-recurrences/tree/00c263ff11582d777c3cfa222ecdbfcd77471b2c/coprime-fibonacci-lucas/lean/CoprimeSums). Clone the repository with both projects so Lake can resolve the relative dependency.

## Reproduce the checks

From this directory, with Lean and Mathlib pinned to 4.36.0, run

```sh
lake exe cache get
lake --wfail build PrimeWordsSolution
lake build PrimeWordsChallenge
sh compare.sh
```

The [Solution](PrimeWordsSolution.lean) imports the proofs. The independent Challenge contains statement placeholders so Comparator can check the [target list](comparator.json) against a separate specification. The proof modules contain no placeholders. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

The [comparison script](compare.sh) needs `leanexport` and the Lake Comparator command. It forwards extra options to Comparator. For independent replay, specify a local configuration with con-ron and nanoda alongside the Lean kernel.
