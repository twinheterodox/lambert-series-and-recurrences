# Review guide

[Paper](../output/pdf/mersenne-greedy-survival.pdf) · [Exact checks](../checks/README.md) · [Sources](../sources/README.md)

An independent AI audit on 26 December 2026 checked the mathematics and exposition of the 16-page first draft. It found no proof gaps and independently reproduced the 58 certificate rows, 1,353 factorizations, 2,627 primality checks and 66,560 decisions in the original small example.

The auditor separately proposed allowing prescribed decisions in Theorem 3. This revision incorporates that proof, uses the permitted bit changes in Corollary 14 and adds a numerical example beginning with take, skip, take. These additions have been checked locally and fall outside the first audit. No formal verification is claimed.

## The main argument

1. **Detection, Lemmas 6–7.** A first failure forces an undecided answer at every later test in its band. Check the margin for omitted copies and the artificial excess. The conditional probability estimate requires fresh bits at the parent given all its descendants. Sibling calculations can share bits.
2. **Paths and sites, Lemmas 8–10.** The count with multiplicities controls the probability of an undecided answer. The count of distinct sites controls the number of bits used. In Lemma 9 check that the product data specify the mixed-radix remainders even with repeated factors. The total delay controls the sum of the recorded corrections.
3. **Denominators, Lemma 11 and Theorem 1.** The inspected positions work for all prefixes and translates. The discrepancy bound still has to cover every possible assignment of the inspected bits. Check the factor $2^s$, the removal of zero frequencies and the estimate for divisors of a nonzero frequency. The longer linear prefix is for aggregate counts.
4. **Repetition, Lemma 13 and Theorem 2.** The first crossing of the multiplier threshold bounds the accumulated offset even when the crossing multiplier is very large. In the counting argument, the continuous comparison is used only for membership in the initial interval. The test still reads the actual repeated word.
5. **Numerators, Theorem 3 and Corollary 14.** The number of disjoint tests must be uniform in the prefix cutoff. Check the choice of a dyadic interval, the two signs of the phase correction from the leading bit, and why all the targets have the prescribed decisions. Only intervening marked bits count against the change allowance. The protected beginning and final one stay fixed. Coprimality is asserted for one center. The least-period argument spends at most one change per distinct prime factor of the period.
6. **Limits, Proposition 15.** Verify how the perturbations beyond the prefix fit inside the detection allowance, why finite exclusion persists and why a finite representation rules out an infinite one.

## Numerical evidence

Section 2 uses the 58 rows of [the certificate](../checks/certificate.txt) to cover a consecutive interval of possible first failures. The two small runs, the placement checks and the planted gaps in the [verifier](../checks/README.md) can be checked separately. The paper makes no claim of infinite survival for a particular rational of even reduced denominator.
