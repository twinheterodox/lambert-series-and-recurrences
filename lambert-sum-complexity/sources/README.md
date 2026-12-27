# Sources and proof dependencies

[Primary manuscript](../output/pdf/lambert-sum-complexity.pdf) · [Review guide](../review/README.md)

## Divisor counts and affine rows

- [Erdős, 1988, p. 105](https://doi.org/10.1017/CBO9780511897184.009) states the question about arbitrary infinite selections. His [1948 paper, pp. 63–65](https://www.renyi.hu/~p_erdos/1948-04.pdf) uses congruences on consecutive divisor counts for the complete series.
- [Tao and Teräväinen, §§5.1–5.2](https://arxiv.org/abs/2512.01739v2) shift and dilate prime tails and combine them to cancel early terms. [The three-factor argument, §§2 and 4](https://hexagonmath.org/2612.01341v1) tracks divisors lost when removing a prime and uses reflected choices. [Variation of the coefficients, Lemmas 5–6](https://hexagonmath.org/2612.03007v1) supplies earlier simultaneous sieve and witness arguments.
- [Hong, growing prime-factor bounds, v1](https://hexagonmath.org/2612.08114v1) is the principal input. Theorem 1 concerns positive selections. This paper uses the residue estimate of Lemma 3(i) and reviews its divisor-average consequence for unequal slopes. Compare Lemma 4 for positivity, §3 for the monomial and reflection construction, and §4 for the early vector space. [Hong’s earlier determinant argument, equation (2)](https://doi.org/10.5281/zenodo.25462274) explains the divisibility step.
- [Ringer, Appendix F.11.1, pp. 134–135](https://hexagonmath.org/2612.01141v1), [Cook, Lemma 6.57](https://wcook04.github.io/practical-formal-verification/papers/erdos257-mersenne-reasoning-surface.pdf) and [Reciprocal mass, §3.2](https://hexagonmath.org/2612.02914v1) give relevant prime-power comparisons. The present signed witness uses two translated rows on the same sieve sample.

## Prime choices and counting

- [Mertens, pp. 52–53, formulas (13)–(15)](https://doi.org/10.1515/crll.1874.78.46) gives the reciprocal-prime and product estimates. [Williams, Theorem 1](https://doi.org/10.1016/0022-314X(74)90032-8) gives the product estimate in fixed arithmetic progressions.
- [Green and Tao, Theorem 1.2](https://doi.org/10.4007/annals.2008.167.481) applies to a positive relative upper density of primes. This is used for single-prime labels in the first two theorems. The signed theorem uses a separate bounded construction.
- [Shelah, end of §1](https://doi.org/10.2140/pjm.1972.41.247) records the finite shattering bound and the parallel work of [Sauer](https://doi.org/10.1016/0097-3165(72)90019-2). Sauer’s publisher PDF was inaccessible in this review. The manuscript proves the bound by induction. The grid count for complex polynomial images follows from interpolation in the text.
- [Ordered sequences of prime colors, §1.1 and Theorem 1](https://hexagonmath.org/2612.01396v1) assumes that each color occurs on infinitely many primes. Some primes may remain uncolored. The squarefree sums for distinct nonempty words are linearly independent over the rationals together with $1$. Here Corollary 4 requires only that each word in the family occur infinitely often. The single-selection consequence of Theorem 1 also allows words of unbounded length and repeated prime factors.
- [Kovač and Tao, Remark 4.1](https://arxiv.org/pdf/2406.17593v4#page=13) observe that two different selections give different sums. Section 1.1 proves the strict tail inequality for each integer base $b\ge2$ and gives an example of cancellation with signed coefficients.

The review covered these statements and the arguments used in the manuscript. It did not repeat upstream formal verifications or establish priority.
