# Linear independence of Lambert sums for ordered sequences of prime colors

[Read the paper](output/pdf/ordered-prime-lambert-sums.pdf) · [LaTeX source](paper/ordered-prime-lambert-sums.tex) · [Verification archive](output/pdf/ordered-prime-lambert-sums-checks.zip) · [Review history](review/README.md)

Take all products $pq$ of primes $p<q$ with $pq\equiv3\pmod4$. Add the term $1/(2^{pq}-1)$ when $p\equiv1\pmod4$ and subtract it when $p\equiv3\pmod4$. **We prove that the result is irrational.**

## All orders at once

Give each of finitely many colors to an infinite set of primes. Use disjoint sets and leave any other primes uncolored. For a finite nonempty sequence $w$ of colors, read the primes of each product in increasing order and put

$$
L_w(b)=\sum_{\substack{p_1<\cdots<p_k \\ \chi(p_i)=w_i}}\frac{1}{b^{p_1\cdots p_k}-1}.
$$

For each integer $b\ge2$ we prove that $1$ and all $L_w(b)$ are linearly independent over the rationals. The colors may repeat and the sequences may have different lengths. Our [earlier theorem](../arbitrary-prime-classes/README.md) gives the sum over all orders of any given color counts. Here we can separate red–red–blue, red–blue–red and blue–red–red.

## Adding a signed subseries

We also prove that the family stays independent when we adjoin one further sum

$$
\sum_{m\in E}\frac{a_m}{b^m-1}
$$

with bounded nonzero integer weights. Here $E$ is any infinite set of composite integers with a uniform bound on the number of prime factors counted with multiplicity, and each prime divides only finitely many members of $E$. For example, color successive primes alternately red and blue. We may adjoin the sum over $(2,3),(5,7),(11,13),\ldots$ even though those pairs are already part of the red–blue sum.

## Lean

[Verified targets and proof sources](https://github.com/twinheterodox/lambert-series-and-recurrences/blob/89b8cff3f3bc6cd16284258af9ade927773bab7d/ordered-prime-lambert-sums/lean/README.md) · [Current project](lean/README.md)

Comparator verified the linear independence of $1$ and all the word sums (Theorem 1) and the joint rationality criterion for a word combination and a signed series (Theorem 2). The 28 statements include the consecutive pairs, the residue class examples and the fractional moment bound in Section 1.

The [14 December proof](https://github.com/twinheterodox/lambert-series-and-recurrences/blob/e55fc6afba19da174595af851ea7f69f2c30e57e/ordered-prime-lambert-sums/lean/README.md) covered the signed rows and inclusion–exclusion. The [16 December proof](https://github.com/twinheterodox/lambert-series-and-recurrences/blob/ccb6f0e7ae511351a5a24dac88c8b9b85c39e50a/ordered-prime-lambert-sums/lean/README.md) established both main theorems. The [current proof](lean/PrimeWords/Rational.lean) also proves convergence for $b \ge 2$ before identifying the sum for each word.

## Reproduce the paper

Run `python3 tools/build_paper.py` from this directory with Python 3.9 or later and pdfLaTeX. The script checks agreement between two clean PDF builds, creates the verification ZIP and runs its contents after extraction. See the [verification guide](checks/README.md) and [build record](paper/build-record.json).

The project-owned material is distributed under the [Apache License, Version 2.0](../LICENSE).
