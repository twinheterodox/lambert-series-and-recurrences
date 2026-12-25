# Sparse binary digits and rare repetitions in Mersenne subsums

[Paper on Hexagon](https://hexagonmath.org/2612.03199v1) · [Statements](RareRepeatsChallenge.lean) · [Proofs](RareRepeats.lean) · [Scope and credits](formalization.yaml)

Lean proves the interval lemma and both lower bounds on common lists. The construction with separated repeats assumes a prime number theorem error bound. The sparse binary and divergence results and the existence of disjoint Liouville pairs assume that bound and a dyadic approximation estimate for irrational thin subsums.

## Constructions

- `listed` — The count and eventual locations of binary ones in Theorem 1 and the divergence consequence of Proposition 2. After any finite initial decisions, continuum many distinct Liouville sums have O(log log X) binary ones through X. All sufficiently late ones can be required to lie among primes, among squares or on one fixed list as in the repeat result. The selected exponents in each sum have divergent reciprocal sum. The same fixed list works for both constructions. The selected binary digit conclusions are the count and eventual location of the ones. The eventual inequalities k_{i+1} > 1.05 k_i and k_{i+2} > k_i^(1+δ) for their successive positions in Theorem 1 are outside this selection.
- `common_repeats` — Theorem 3, small targets. One list with O((log X)²) entries through X and one δ > 0 suffice to write every sufficiently small positive real as an infinite Mersenne subsum with a second copy allowed only on the list. Repeats i < j satisfy j > i^(1+δ) and each representation uses O(log log X) repeats through X.
- `signed` — Theorem 5, existence. For every rational x of even reduced denominator with 0 < x < W there are disjoint infinite selections whose sums are Liouville numbers and whose first sum minus the second equals x.

[Ordinary](RareRepeats/Ordinary.lean) gives an injection from infinite Boolean sequences into the resulting **values**. [BinaryDigits](RareRepeats/BinaryDigits.lean) reads the i-th digit from the parity of the integer part of 2^i times the sum. [SparseDigits](RareRepeats/SparseDigits.lean) counts these positions and uses long gaps between them to contradict the thin-series bound if the reciprocal sum converges.

A possible repeat and a possible binary digit both lead to a finite test of the remaining sum. [Early](RareRepeats/Early.lean) and [Late](RareRepeats/Late.lean) bound the failures. [Available](RareRepeats/Available.lean) supplies two surviving choices. [Catalogue](RareRepeats/Catalogue.lean) and [ListSize](RareRepeats/ListSize.lean) build a single list by selecting a prime in each dyadic cell where possible and using the left endpoint otherwise. [Represent](RareRepeats/Represent.lean) proves the infinite representation and the count of repeats.

[Signed](RareRepeats/Signed.lean) first chooses a finite signed prefix. If ordinary choices fail, [ForcedSign](RareRepeats/ForcedSign.lean) applies the repeat construction to the complement. If they succeed forever, [MassWindow](RareRepeats/MassWindow.lean) finds a zero followed by a one and another nearby one. [FreeSign](RareRepeats/FreeSign.lean) uses those positions to introduce a negative term. [Approximate](RareRepeats/Approximate.lean) proves the Liouville property for sparse sums and their rational translates.

## Literature hypotheses

The repeat result uses only the first input. The continuum and signed results use both.

PrimeEstimate. For θ(x) the sum of log p over primes p ≤ x, every ε > 0 satisfies |θ(x) − x| (log x)² ≤ εx for all sufficiently large real x.

T. Trudgian, [Updating the error term in the prime number theorem](https://arxiv.org/pdf/1401.2689v2), Theorem 1 on page 3, taking the asymptotic consequence.

DyadicEstimate. If the reciprocals of the selected positive indices have finite sum and the Mersenne subsum y is irrational, then |y − p·2^(−h)| > 2^(−2h) for every integer p and all sufficiently large h.

S. Ringer, [The Erdős–Borwein constant and the digits of Lambert series](https://hexagonmath.org/2612.01141v1), Proposition 9.5(i), base two, Boolean coefficients and η = 1 for irrational subsums.

For the first input the exponential decay in the square root of log x dominates every fixed power of log x. The index zero contributes zero and is absent from all counts.

## Two inputs proved here

The full sum W = ∑_{n ≥ 1} 1/(2ⁿ − 1) is irrational.

P. Erdős, [On arithmetical properties of Lambert series](https://www.renyi.hu/~p_erdos/1948-04.pdf), J. Indian Math. Soc. 12 (1948), theorem on page 63 at t = 2.

[FullSum](RareRepeats/FullSum.lean) proves irrationality by applying the [coloring lemma](RareRepeats/LambertVariation/Common.lean) to the constant sequence 1. If the sum were rational, then for any sufficiently large prime p the lemma with ε = 1 would give an index n for which the sum over unitary divisors of p is odd. Those divisors are 1 and p. The two coefficients at n and np add to 2.

[Thin](RareRepeats/Thin.lean) applies the [sparse Lambert series criterion](RareRepeats/SparseLambert/Rational.lean) to the indicator of the selected indices. When their reciprocal sum converges, rationality forces finite support. The sum is then a finite prefix with an odd clearing denominator, since every positive-index denominator is odd. This supplies the rational case of `ThinObstruction`. The irrational case is exactly `DyadicEstimate`.

## Unconditional results

- `RareRepeats.hole` — Every closed interval of length 0 < s ≤ 1 contains a closed interval of length s²/8192 at distance at least s²/8192 from any one prescribed translate of the ordinary subsum set. Lemma 11.

**Shared hypotheses for both bounds (Theorem 4).** Fix η > 0. Assume every sufficiently small positive dyadic has a representation with at most two copies of each term. There is one cutoff H for all these representations. Each repeated index i ≥ H belongs to E and every later repeat j satisfies j > i^(1+η).

- `RareRepeats.local_bound` — For every δ > 0 and all sufficiently large integers n, E contains at least η log₂ n − 1 − δ positions in (n, 2n]. Theorem 4, first inequality.
- `RareRepeats.total_bound` — For all sufficiently large real X, E contains at least (η/2)(log₂ X)² − (3 + 3η/2) log₂ X positions in [1, X]. Theorem 4, second inequality.

### Lower bound proof

Write $w_n=1/(2^n-1)$ and let $R_n$ be the sum of all terms after $n$. Two successive comparisons of a term with twice its successor give $w_n-R_n \ge (5/8)4^{-n}$. Comparing finite prefixes shows that other prefixes cannot fill this gap. This gives the interval in Lemma 11.

Consider dyadics strictly between $R_n+(9/16)4^{-n}$ and $R_n+(10/16)4^{-n}$. For large $n$ the first repeat must lie in $(n,2n]$, and all later repeats together contribute at most the tail after $\lfloor n^{1+\eta}\rfloor$. Each of the $k$ possible first repeats gives a translate of the ordinary subsum set. Applying Lemma 11 once per translate leaves an interval far enough from every translate to force $n^{1+\eta}<(2n+17)2^k$ by dyadic density. Taking logarithms gives the local estimate. Summing over disjoint intervals with $n$ a power of two gives the cumulative estimate.

## Scope and credits

The stronger quantitative mass estimate, larger repeat targets, the prescribed grid formula and exponent, higher powers, and the multiplicity and avoidance refinements for signed differences are outside this selection.

The early argument adapts propagation and record lemmas from [Sparse Mersenne shifts](https://github.com/twinheterodox/lambert-series-and-recurrences/tree/8325e9fe93c86865a27f9044797193641685acb6/sparse-mersenne-shifts/lean/MersenneShifts). The sieve adapts estimates from [Variation](https://github.com/twinheterodox/lambert-series-and-recurrences/tree/25d47ed5e5d0888c54073a71532dd15c456c47c9/lambert-sum-variation/lean/LambertVariation). The proof of the coloring lemma uses 70 modules from Variation. The 17 modules for the sparse criterion come from [FixedShifts](https://github.com/twinheterodox/lambert-series-and-recurrences/tree/22fbfbf133fcac6521ddde7a02a71f009a8c8c0b/fixed-mersenne-shifts/lean/FixedShifts/SparseLambert), adapted there from [SparseLambert](https://github.com/twinheterodox/lambert-series-and-recurrences/tree/b61826511db4708f5494c2aab2b1e928a757b65d/sparse-lambert-sums/lean/SparseLambert). All these projects are by twinheterodox. The two imported module sets compile here with only local import paths changed.

## Reproduce the checks

From this directory with the pinned Lean 4.36.0 and Mathlib dependencies, run

```sh
lake --wfail build RareRepeatsSolution
sh compare.sh
```

The second command requires the Comparator and Lean export tools on the search path. The comparison uses the [target list](comparator.json). Only the separate Challenge uses statement placeholders. The proof was replayed independently with Lean, con-ron and nanoda. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

Prepared with OpenAI Codex. The [metadata](formalization.yaml) distinguishes the paper preparation and audits from the subsequent Lean work.
