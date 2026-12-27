# Finite checks for Binary digits and integer carries in Mersenne subsums

From the directory containing this guide run

```sh
python3 -I check.py | diff -u expected-output.txt -
```

Use Python 3.10 or later with assertions enabled. Only the standard library is needed. A successful comparison prints no differences.

- **Ordinary binary carries.** For all 128 subsets of $1,\ldots,7$, compute the first 32 digits directly from the rational sum. Sum each exponent’s future occurrences by a geometric series and check the carry rule in all 4,096 positions, including the twelfth place for the pair $3,4$.
- **Subsets.** Vary all three group sizes from one to three. Enumerate all 2,744 patterns of primes present, reverse the indicated choices and compare the direct count with the baseline plus the number of successful groups.
- **Sign of the error.** With periods 1 through 10, use every numerator $0\le C<2^P-1$ and every distance $1\le j\le P$. Check 18,379 fractional parts exactly.
- **Changing targets.** For each word length from 2 through 16, check the entire orbit of $1-1/(2^\ell-1)$. All 135 positions have the stated next digit and stay at least $2^{-\ell-1}$ from the two digit boundaries on the circle.
- **Even blocks.** For every even $N$ from 4 to 64 use just the even exponents in $(N,2N]$. For $N<m\le 2N$, compare the circle distance of the shifted sum to $1/3$ and bound the total error over the block. There are 1,054 shifts. These examples test the component of the counterexample coming from a single interval.
- **Reduced fractions.** For periods 6, 12, 18 and 24, two functions of the gcd and two interior sample points per residue give 240 comparisons. The test includes centers outside the unit interval.
- **Periodic carries.** For all 81 signed assignments on divisors of 6 with coefficients in $\{-1,0,1\}$ and bases 2, 3 and 6, check 1,458 shifts, including their backwards residues through depth 13.

The tests concern finite identities. The limiting laws and almost-sure assertions use the proofs in the manuscript.

The project-owned code and results are available under the Apache License, Version 2.0. The verification archive includes the license at its root.
