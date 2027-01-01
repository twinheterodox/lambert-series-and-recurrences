# Sources and reading guide

The [manuscript](../output/pdf/erdos-257-large-bases.pdf) gives the full bibliography. The proofs of both theorems include the sieve argument they use.

## The question

- [Erdős, 1948, pp. 63–64](https://users.renyi.hu/~p_erdos/1948-04.pdf) treats the full Lambert sum and gives the congruence method for its divisor expansion.
- [Erdős, 1968, p. 222, (2)](https://users.renyi.hu/~p_erdos/1969-09.pdf) considers arbitrary integer bases. He regards a rational example as plausible. He proves irrationality for pairwise coprime exponents with convergent reciprocal sum and states the extension without the coprimality assumption. [Cook, §1.1](https://wcook04.github.io/practical-formal-verification/papers/erdos257-mersenne-reasoning-surface.pdf) gives a proof and the comparison of the shifted tail with its original value.
- [Erdős and Graham, p. 62, (iii)](https://mathweb.ucsd.edu/~ronspubs/80_11_number_theory.pdf#page=58) and [Erdős, 1988, p. 105](https://users.renyi.hu/~p_erdos/1988-22.pdf#page=4) discuss [the base-two question](https://www.erdosproblems.com/257).
- [Hong, Corollary 16 and §9](https://hexagonmath.org/2612.04466v1) gives a conditional negative answer at base two and discusses the earlier dyadic argument recorded by Cinna Davis. The latter is the 11 December 2026 note *A fixed prime-tuple distribution hypothesis would refute Erdős 257*, file prime-tuples.md in the history of the [research repository](https://github.com/1337isnot1337/solved-conjectures). The historical file was consulted at its original path under research/erdos-257-mersenne-subseries. It is no longer there on the default branch. See [Hong, §9, p. 18](https://hexagonmath.org/pdf/2612.04466v1#page=18) for the statement and attribution. The prime-distribution assumptions play no role in the present proofs.

## The proof

- [Variation of the coefficients of a rational Lambert sum, Lemmas 5–6](https://hexagonmath.org/2612.03007v1) develops a sieve with different cutoffs at successive depths and extracts exponents having a bounded small factor and a bounded number of new prime factors. The proof of [Lemma 6, p. 8](https://hexagonmath.org/pdf/2612.03007v1#page=8) studies the growth of maximal counts when extra primes are allowed. In §5.1 the cofactor at the chosen depth has an absolute factor bound, so a fixed increment suffices.
- [Hong, Theorem 1, Corollary 2, Lemmas 3–4 and §4](https://hexagonmath.org/2612.08114v1) gives the comparison for the complementary range of prime-factor counts, constructs many disjoint products and inserts them to raise a selected divisor count. Only the comparison in §1.1 of the present paper invokes the growing-layer result.
- [Prime patterns in rational Lambert sums, §2 and Lemma 5](https://hexagonmath.org/2612.09401v1) discusses primitive quotients in the sieve, compares two cuts by changing a prime power and proves a disjoint-selection statement with parameters that may depend on the sum. The present proof controls the number of variable divisors using the least possible multiplier, then uses two placements of a bounded change to make the parameters absolute for nonnegative coefficients.
- [Kakeya, p. 251](https://doi.org/10.11429/ptmps1907.7.14_250) gives the interval criterion for subsums. Section 8 proves directly the needed case with repeated terms.

The historical and comparison references were checked at the passages indicated. No independent verification of their complete proofs or Lean projects is claimed.
