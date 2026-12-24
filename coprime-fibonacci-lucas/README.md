# Linear independence of reciprocal Fibonacci and Lucas sums over pairwise coprime indices

[Read the paper](output/pdf/coprime-fibonacci-lucas.pdf) · [LaTeX source](paper/coprime-fibonacci-lucas.tex) · [Verification archive](output/pdf/coprime-fibonacci-lucas-checks.zip) · [Review history](review/README.md)

Could the sums of reciprocal Fibonacci and Lucas numbers over the primes have a rational difference? **We prove that their difference lies outside $\mathbb{Q}(\sqrt{5})$.**

## Main result

For every infinite set $S$ of positive integers in which no two distinct members share a prime factor, we prove that

$$
1,\qquad \sum_{n\in S}\frac{1}{F_n},\qquad \sum_{n\in S}\frac{1}{L_n}
$$

are linearly independent over $\mathbb{Q}(\sqrt{5})$. Here $F_n$ and $L_n$ are the Fibonacci and Lucas numbers.

[Duverney, Suzuki and Tachiya](https://arxiv.org/abs/1908.07290v1) proved joint independence for odd indices with $\sum_{n\in S}1/n<\infty$. The one possible even index adds only rational terms.

When the reciprocal sum diverges, the primes in $S$ account for the divergence. The composite members have distinct least prime factors, so their reciprocals sum to at most $\sum_p 1/p^2$. [Ringer’s Corollary 9.18](https://hexagonmath.org/pdf/2612.01141v1#page=41) allows such additions to the prime indices. Together these results already place each sum separately outside $\mathbb{Q}(\sqrt{5})$ for every $S$ above. **Theorem 1 rules out cancellation between the two sums in the divergent case.**

## Changing the summands

Choose either $1/F_n$ or $1/L_n$ at every index. We prove that two such sums differ by a rational number exactly when the choices disagree only finitely often. With infinitely many changes the difference lies outside the quadratic field.

Theorem 2 allows arbitrary pairs of coefficients from a fixed finite list. Theorem 3 treats any fixed period in the geometric expansions. Its applications include the two Lucas sequences, the four divisor series of Duverney, Suzuki and Tachiya, and Lambert sums at all positive integer powers of one base.

## Lean

[Verified targets and proof sources](https://github.com/twinheterodox/lambert-series-and-recurrences/blob/5903a1a339a2c2df83197d0f8350c9298220a1df/coprime-fibonacci-lucas/lean/README.md) · [Current project](lean/README.md)

Lean proves Theorems 1–3 and Corollaries 4–6, including the periodic criterion for complex bases. It also proves the choice and simultaneous independence results in Section 1.

The [earlier proof](https://github.com/twinheterodox/lambert-series-and-recurrences/tree/1e019c3381b1f054b9c7ae6f252a5a23f32f6b24/coprime-fibonacci-lucas/lean) assumed the period-four criterion. The current proof establishes the full periodic criterion in Theorem 3. It samples coprime divisors directly, constructs the records and proves its own growth and counting estimates.

## Reproduction

From this directory, run the following command with Python 3.9 or later and a TeX installation including pdfLaTeX, the AMS packages, geometry, microtype, xcolor and hyperref.

~~~sh
python3 tools/build_paper.py
~~~

The script compares two clean PDF builds and replays the three programs from a newly extracted verification archive. See the [instructions for the checks](checks/README.md) and the [build record](paper/build-record.json). The proof is independent of computation.

Project-owned files are licensed under the [Apache License, Version 2.0](../LICENSE). The archive includes the full license.
