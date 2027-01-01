# Sources and scope

Numbers below refer to the [bibliography](../output/pdf/normal-lambert-expansions.pdf#page=17). This guide identifies the specific mathematical inputs and points of comparison.

## The question and the sets of sums

- **[4–5]** [Erdős, 1948, pp. 63–64](https://users.renyi.hu/~p_erdos/1948-04.pdf) gives the divisor expansion and the irrationality of the full positive-base series. We use the latter for the three-symbol observation in §6.1. The question about infinite selections occurs at the bottom of [Erdős, 1988, p. 105](https://users.renyi.hu/~p_erdos/1988-22.pdf#page=4).
- **[3, 8–9]** [Kakeya, p. 251](https://doi.org/10.11429/ptmps1907.7.14_250) gives the interval criterion for subsums. [Kovač and Tao, Remark 4.1](https://arxiv.org/abs/2406.17593v4) give separation by the first unequal choice. [Cook, Theorems 1.8 and 1.11](https://wcook04.github.io/practical-formal-verification/papers/erdos257-mersenne-reasoning-surface.pdf) gives the binary geometry and the greedy criterion. Section 2 works with individual rows in any integer base and proves the positive probability of an admissible free row at every interior total.
- **[15, 18]** [Rare repetitions, Theorem 3](https://hexagonmath.org/2612.03199v1) obtains a representation of each interior sum using the second copy rarely. [Theorem 1 of *How many copies are needed for a rational Lambert sum?*](https://hexagonmath.org/2701.00804v1) gives unique expansions under an allowance of $b-1$ copies in sufficiently large bases. Both comparisons concern the copies themselves. The sparse set in Theorem 2 is where copies are observed.

## Joint distribution

- **[6, 16]** [Hong, §§2–4, particularly Lemma 3 and (5)](https://hexagonmath.org/2612.04767v1) computes earlier choices from blocks of the target and bounds the endpoints of dependency paths. See also [our work on surviving rational targets, §§4–5](https://hexagonmath.org/2612.08691v1). Here a long fixed prefix allows the direct overlap estimate in §3.4. Lemma 8 averages several isolated free digits simultaneously. One is enough for exact cancellation in the four-choice binary case. For other alphabets their contributions may each have strictly positive modulus below one.
- **[11, 19]** [Petrow, Theorem 2.15, (2.6)](https://metaphor.ethz.ch/x/2018/hs/401-3100-68L/IANTnotes2018.pdf) gives the needed prime reciprocal sum. [Weyl, Satz 3, p. 319 and pp. 344–346](https://zenodo.org/records/2425535) gives the multidimensional criterion and the almost-everywhere result for multiplication by a sequence of distinct positive integers. The metric theorem is used in §7.2. In §7.1 the integer-base criterion uses a finite-block calculation and a second moment.

## Sparse recovery

- **[12, 14]** [Ringer, Appendix F.11.1, p. 134](https://hexagonmath.org/pdf/2612.01141v1#page=134) changes one prime coordinate while protecting nearby valuations. [Lambert sums over power classes, §5.1, Lemma 9](https://hexagonmath.org/2612.03097v1) uses this at a record prime power. The present argument fixes an arbitrary sufficiently large position and rounds separately for each squarefree divisor before performing inversion.
- **[7, 13, 17]** The external sampling input is [Erdős Problem 257 in all sufficiently large bases, Lemma 3, parts (i) and (iii), proved in Appendix A](https://hexagonmath.org/2701.00210v1). It develops the progression sieve in [Variation, Lemma 5](https://hexagonmath.org/2612.03007v1) and [Hong, Lemma 3](https://hexagonmath.org/2612.08114v1). The constants are uniform in the progression, but the threshold for the sampling scale can depend on it.
- **[20]** [Zsigmondy, Satz 5, p. 283](https://zenodo.org/records/2131326) provides a prime of prescribed order at indices greater than six. The exceptional initial part is handled directly in base two.

## Geometric comparison

- **[1–2]** [Baker, Remark 7.4 in arXiv v1](https://arxiv.org/abs/1701.06773v1) attributes the binary interval question to Kempton. [Baker and Kong, Theorems 1.1–1.2 and the end of §6](https://pure-oai.bham.ac.uk/ws/files/84176324/Complexity_Champernowne_21_11_2019.pdf#page=29) distinguish the prescribed-length results from full normality. They separately request a specific iterated function system. Proposition 12 supplies examples and leaves the interval question open.
- **[10]** [Nistal, §1](https://aixiv.online/abs/2612.05544) interleaves two digit strings for simple normality at the square-root base. Section 7.2 uses joint uniform distribution for all block lengths and allows higher roots. The integer case in §7.1 treats every alphabet size $q=bk$ with $k$ an integer at least two. No conclusion about priority is drawn from this comparison.
