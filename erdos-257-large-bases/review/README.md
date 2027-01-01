# Review guide

An independent AI audit on 31 December 2026 found no substantive mathematical gap in the 13-page draft. It covered both theorems, the sieve, the argument with repetitions, Proposition 9, the finite version of Corollary 10, and the bounds in §8. The auditor reviewed the exposition, rebuilt the PDF and verification archive, and supplied independent computations.

The [revised manuscript](../output/pdf/erdos-257-large-bases.pdf) ran to 14 pages before the Lean note was added. The audit proposed the two strengthenings below. The authoring agent checked and incorporated them. The finished revisions have not had a second independent review.

The subsequent [Lean formalization](https://github.com/twinheterodox/lambert-series-and-recurrences/blob/346c3a510197b4111e43a2cfbbc0268cff312add/erdos-257-large-bases/lean/README.md) proves convergence, Theorem 1 with repetitions and Theorem 2 with a fixed pair and a count of distinct exponents. It includes both consequences in the abstract. The additional packing claim of Proposition 9, Corollary 10, the limit superior refinements, examples, comparisons and §8 are outside its scope.

## What changed

- **Theorem 2 and §7.1.** The conclusion now allows up to $b$ copies per term. Among an unbounded sequence of intervals the same multiplier and the same number of distinct large primes recur. The count in those intervals concerns distinct exponents. Pairwise coprimality in Proposition 9 concerns a separate, smaller selection.
- **Corollary 10 and §7.2.** A family of divisors can be infinite if its counting function has a fixed power saving. The proof applies the lower bound of Theorem 2 and counts all multiples of the possible large divisors. The example uses $n^2+1$. The finite-family argument also gives a smaller cutoff.
- **Clarifications.** Lemma 3 specifies coprimality for every progression parameter. Sections 4 and 5.1 identify the two earlier comparison and growth arguments. The opening states the limitation on the numerical cutoff.
- **Checks.** Six finite models for the counting arguments in §§7.1–7.2 were added after the review.

## Main points for a referee

1. **Which constants are absolute?** The initial cutoff in Lemma 4 may depend on a rational denominator. The period in (3), the modulus of a progression and the scale at which the sample estimates start may also depend on the example. The constants in (9), Lemmas 6–8 and Proposition 9 have to be independent of those data.
2. **The sieve.** Check the duplicate offset at depth $J$, the product truncation in Appendix A and the effect of conditioning on the sieve. Through $H$ it matters that the quotient is coprime to the whole modulus. Beyond $H$ the full count can be used because of the bound for the gcd at all later depths.
3. **Paired progressions.** Check (8) separately before and after the prescribed window. Only the bound using $|J-j|$ is needed after $H$. In (9) the small factor can have many divisors. Counting the complementary divisors after cancelling the common contribution is essential.
4. **The order of choices in Lemma 6.** First fix $k,K$. Choose $t$ subject to (11) and the lower bound on $V(t)$. This fixes $J,H$ before the product $v$ is chosen. The new cofactor at depth $J$ contributes at most $R_0$ factors, independently of $J$. The scale $X$ tends to infinity last.
5. **Repetitions.** In Lemma 7 check the difference between the maximal multiplicity $m$ on arbitrarily late products of bounded length and the global cap $M$. The unmarked side uses the former. Mixed products on the marked side may require the latter. The number of witnesses inserted is absolute.
6. **Two uses of Lemma 7.** The proof at depth one needs $b$ large compared with $M$. The later placement in Lemma 8 uses only $M\le b$. For Proposition 9 return to the fixed first pair of progressions, even though the bound on $a_0$ was obtained using another pair.
7. **Fixed pair of parameters.** The partition used in §7.1 has $O(\log X)$ intervals and a bounded number of pairs $(c,h)$. Check the loss in reciprocal mass, the passage from $X$ to $x$ and the extraction of one pair only along a subsequence. No threshold uniform in the selection is claimed.
8. **Infinite families.** A divisor $q>A_*$ of $c p_1\cdots p_h$ must use a prime above $x^\beta$. Verify the count even when many different $q$ divide one exponent. The implied constant may depend on the family.
9. **Endpoint and scope.** The least multiplicity in §8 is defined using infinitely many terms. Check why a finite sum cannot equal $1/b$. The result does not decide whether a rational sum exists with $b-1$ copies.

The [verification notes](../checks/README.md) describe the finite calculations. The [source guide](../sources/README.md) separates the background on base two from the inputs to the proof.
