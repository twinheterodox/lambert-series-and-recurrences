# Finite checks for Prime patterns in rational Lambert sums

From the directory containing this guide run

```sh
python3 -I check.py | diff -u expected-output.txt -
```

Use Python 3.10 or later with assertions enabled. Only the standard library is needed. A successful comparison prints no differences.

- **Signed sum.** For $b=2,3,10$ and $1\le n\le128$, check that the first $n$ terms of the divisor-sum expansion for $b\mu-(b-1)\mathbf1_{\{1\}}$ add to $b^{-n}$. The infinite sum is zero.
- **Two rows.** Compute all four shifts at depths one through three. Check the exact quotients at depth one for labels 41 and 71. At depth three put the prime 73 on either of the two paths without affecting the other.
- **Reflections.** For $K=5$, use two places with $x$ in $1,2,3$ or $3,4,5,6$, and the other coefficient from $-3$ through $3$. Use three incoming error coefficients and nine depths. Count all the outputs in the full boxes. All 15,876 multiplicities equal the powers of two predicted by the available reflections.
- **Path readings.** Three lists of two primes and one extra prime give 104 path and selection combinations. Check the direct divisor count against both the subset projection and the alternating sum after restoring the three removed primes.
- **Two subset sizes.** Split six positions into blocks of sizes 1, 2, 1, 2. Use one product term and two balanced terms that cross the fixed division into halves. For each of 64 entries and 16 pairs of totals, expand the restriction using powers of a seventh root of unity. Check the 1,024 identities by comparing integer coefficients after subtracting the intended value and clearing the denominator.
- **Mixed differences.** Use one to four groups, seven signed rules vanishing above the group count and three sets of additional factors. For all 84 cases the alternating sum reduces to one choice from each difference of groups.
- **Residues.** For moduli 2 through 59 test 30,625 pairs of original and first compensating residues. Check the product and the permutation of the second slot.

These checks do not implement the growing sieve or estimate a first numerical threshold.

The project-owned code and results are available under the Apache License, Version 2.0. The verification archive includes the license at its root.
