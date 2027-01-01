# Sources and reading guide

Numbers refer to the bibliography of the [paper](../output/pdf/lambert-sum-multiplicities.pdf). Section and theorem references below identify the parts of the sources used.

## The question

- **[3–4]** [Erdős, 1968, p. 222, (2)](https://users.renyi.hu/~p_erdos/1969-09.pdf) asks about arbitrary integer bases with no repetitions. [Erdős, 1988, p. 105](https://users.renyi.hu/~p_erdos/1988-22.pdf#page=4) gives the binary question. See [Erdős Problem 257](https://www.erdosproblems.com/257).
- **[7]** [Kakeya, p. 251](https://doi.org/10.11429/ptmps1907.7.14_250) gives the interval criterion. Section 1.1 applies the overlapping intervals directly to repeated terms.
- **[13]** Theorem 1 of [Erdős Problem 257 in all sufficiently large bases](https://hexagonmath.org/2701.00210v1) proves irrationality for every infinite selection at $b>BM$ when up to $M$ copies of each term are available. Section 8 asks whether $b$ copies are necessary for a rational sum using infinitely many terms. Theorem 2 supplies the bounded multiplier and bounded number of prime factors used in §4.1 here. Its Lemma 7 motivates choosing the largest recurrent coefficient. The current proof obtains both extreme ranges from the same four positions and one fixed residue class for the auxiliary prime.

## Detecting a failed representation

- **[2]** [Erdős, 1948, pp. 63–64](https://users.renyi.hu/~p_erdos/1948-04.pdf) uses the divisor expansion and congruences at successive positions.
- **[11]** [Rational subsums with fixed sparse Mersenne shifts, §2](https://hexagonmath.org/2612.02532v1) studies a first failure by inspecting the resulting close approximation at several binary positions.
- **[5]** [Hong, Lemma 1, Theorem 4, §6 and Corollary 16](https://hexagonmath.org/2612.04466v1) gives an interval test, the comparison with Lau and a conditional binary conclusion. Our position is immediately before a prime. Its empty column saves a factor of the base even with up to $b-1$ copies.
- **[8]** [Lau, Proposition 5.1 and pp. 5–6](https://arxiv.org/pdf/2604.15042v3#page=5) controls the number of prime factors at successive shifts of an integer. See Hong, p. 16, for the weighted sum deduction. We require a prime at a specified position and prove our own bound in §5.

## Prime estimates

- **[1]** [Erdős, 1932](https://users.renyi.hu/~p_erdos/1932-01.pdf) gives an elementary proof of Bertrand's postulate. We use it to cover finitely many small intervals and to prove uniqueness of the limiting digit rule.
- **[6, 12, 13]** [Variation, Lemma 5](https://hexagonmath.org/2612.03007v1), [Hong, Lemmas 3–4 and §§3–4](https://hexagonmath.org/2612.08114v1) and [Large bases, Appendix A](https://hexagonmath.org/2701.00210v1) give the decreasing cutoffs, the construction with disjoint sets of primes and the product of truncated inclusion–exclusion bounds. Here one variable is itself prime, two polynomials are quadratic, and the two comparisons use a common prime $h$.
- **[9]** [Maynard, published version, p. 1526](https://compositio.nl/Content/prize2018_maynard.pdf#page=11). We use the exponential error for Hypothesis 1(2) immediately after (6.15) in the proof of Theorem 3.2. The relevant intermediate estimates in [arXiv v2, pp. 9–10](https://arxiv.org/pdf/1405.2593v2#page=9) have different equation numbering. The estimate removes moduli divisible by a possible exceptional prime. The prime lower bound in §5.2 respects that exclusion. Section 5.3 counts integers to get the conditional upper bound even at the excluded prime.
- **[10]** [Petrow, Theorems 2.15 and 4.2](https://metaphor.ethz.ch/x/2018/hs/401-3100-68L/IANTnotes2018.pdf) gives Mertens' estimates and Dirichlet's theorem. The order of the Mertens product follows by taking logarithms of its factors. We also use the prime number theorem, in particular to estimate the sum over small primes in §6.3.

The proofs use published mathematical inputs and the stated theorem of [13]. No unproved prime tuple hypothesis or claimed formal verification of this manuscript is used.
