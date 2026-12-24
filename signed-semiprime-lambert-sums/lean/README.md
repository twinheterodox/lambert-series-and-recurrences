# Signed Lambert sums over primes and semiprimes

[Paper](../output/pdf/signed-semiprime-lambert-sums.pdf) · [Hexagon 2612.01404v1](https://hexagonmath.org/2612.01404v1) · [Statements](SignedPairsChallenge.lean) · [Proof modules](SignedPairs/) · [Metadata](formalization.yaml)

Lean proves the bounded integer criterion for primes and semiprimes, including prime squares. It proves both corollaries and checks why the quadratic-residue example falls outside the earlier criteria discussed in Section 1.

## Main results

[Theorem 1](SignedPairs/Criterion.lean) says the series converges for every allowed sequence. Its sum is rational exactly when the sequence has finite support. In [the definition of the criterion](SignedPairs/Basic.lean) the coefficients vanish off the primes and products of two primes. The same prime may appear in infinitely many pairs.

[Corollary 2](SignedPairs/Families.lean) covers the symmetric difference of two sets and linear independence over the rationals for an arbitrary family of infinite sets with finite pairwise intersections. The extra index `none` represents 1. The older reductions `difference` and `independent` take the criterion as input. The proof of `signed_pairs` supplies it for every base at least two.

[Corollary 3](SignedPairs/Residues.lean) separates the products of odd primes by the quadratic character of the smaller prime modulo the larger. The first flag of `qr` optionally requires both primes to be 1 modulo 4. The second selects squares or nonsquares. The proof fixes the smaller prime at 5 and uses classes 9 and 13 modulo 20 to prove both sets infinite.

## Proof route

Clearing the denominator of a rational value would make every shifted tail an integer. [Obstruction](SignedPairs/Obstruction.lean) rules this out when a supply of prime products creates a controlled change in a divisor sum. Two sets of choices agree on all earlier residue records and disagree in one selected test. This replaces the simultaneous distance argument, which is also verified separately.

[Rectangles](SignedPairs/Rectangles.lean) treats arbitrarily large sets of primes with infinitely many common neighbors. In the other case [Stars](SignedPairs/Stars.lean) rules out infinitely many nonzero prime terms and infinitely many nonzero pairs with any fixed prime. Removing the prime terms leaves a locally finite composite sequence.

[Compare](SignedPairs/Compare.lean) proves divergence and bounds the fractional moments from below using blocks of primes. [Colors](SignedPairs/Colors.lean) proves that even after finitely many corrections per row, no finite coloring recovers the signs in the opening example.

## Statements and proofs

| Lean theorem | Result |
| --- | --- |
| [`mass`](SignedPairs/Basic.lean) | Section 3, total weight of binary choices |
| [`common_bits`](SignedPairs/Basic.lean) | Section 3, simultaneous lower bound on matching coordinates |
| [`half_separation`](SignedPairs/Basic.lean) | Section 3, a choice between zero and one half |
| [`universal_shift`](SignedPairs/Basic.lean) | Section 3, simultaneous distance from every integer vector |
| [`difference`](SignedPairs/Basic.lean) | Section 1, rational difference and finite symmetric difference given Theorem 1 |
| [`independent`](SignedPairs/Basic.lean) | Section 1, integer relations on infinite sets with finite pairwise intersections given Theorem 1 |
| [`signed_pairs`](SignedPairs/Criterion.lean) | Theorem 1, convergence and rationality for all bounded integer weights on primes and semiprimes |
| [`symmetric_difference`](SignedPairs/Families.lean) | Corollary 2, rational differences exactly for finite symmetric difference |
| [`relation`](SignedPairs/Families.lean) | Corollary 2, rational coefficients in a finite relation |
| [`almost_disjoint`](SignedPairs/Families.lean) | Corollary 2, independence with 1 for arbitrary almost disjoint families |
| [`qr_unbounded`](SignedPairs/Residues.lean) | Corollary 3, infinitely many exponents of both signs with either restriction |
| [`qr_separate`](SignedPairs/Residues.lean) | Corollary 3, disjointness of the two sets |
| [`qr_independent`](SignedPairs/Residues.lean) | Corollary 3, independence with 1 in every base, including primes restricted to 1 modulo 4 |
| [`sign_pair`](SignedPairs/Compare.lean) | Section 1, coefficients of the difference in the opening example |
| [`divergent_signs`](SignedPairs/Compare.lean) | Section 1, failure of reciprocal absolute summability |
| [`large_moments`](SignedPairs/Compare.lean) | Section 1, positive lower bound on truncated divisor moments, strengthened to all positive powers |
| [`separate_rows`](SignedPairs/Colors.lean) | Section 1, separating two rows by arbitrarily large primes |
| [`no_colors`](SignedPairs/Colors.lean) | Section 1, impossibility of a finite ordered coloring even with finitely many corrections per row |

This project uses PrimeWords for the Lambert expansion, sieve, locally finite composite case and prime blocks. PrimeWords uses CoprimeSums for sieve estimates. See the [pinned source](https://github.com/twinheterodox/lambert-series-and-recurrences/tree/4d5c7d07ccc9caf4dc35ee20ccb1675999a7bb89/ordered-prime-lambert-sums/lean/PrimeWords). For the [verified revision](https://github.com/twinheterodox/lambert-series-and-recurrences/tree/61d36dd1491523b8a20cf933b7319f2776a273c5/signed-semiprime-lambert-sums/lean), clone the repository and check out `61d36dd1491523b8a20cf933b7319f2776a273c5` with all three projects present. Lake resolves the relative paths to these versions of [PrimeWords](https://github.com/twinheterodox/lambert-series-and-recurrences/tree/ccb6f0e7ae511351a5a24dac88c8b9b85c39e50a/ordered-prime-lambert-sums/lean) and [CoprimeSums](https://github.com/twinheterodox/lambert-series-and-recurrences/tree/00c263ff11582d777c3cfa222ecdbfcd77471b2c/coprime-fibonacci-lucas/lean).

## Reproduce the checks

From this directory, with Lean and Mathlib pinned to 4.36.0, run

```sh
lake exe cache get
lake --wfail build SignedPairsSolution
lake build SignedPairsChallenge
sh compare.sh
```

The [Solution](SignedPairsSolution.lean) imports the proofs. The independent Challenge contains statement placeholders so Comparator can check the [target list](comparator.json) against a separate specification. The proof modules contain no placeholders. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

The [comparison script](compare.sh) needs `leanexport` and the Lake Comparator command. It forwards extra options to Comparator. For independent replay, specify a local configuration with con-ron and nanoda alongside the Lean kernel.
