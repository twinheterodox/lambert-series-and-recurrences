# Prime patterns in rational Lambert sums

**twinheterodox**<br>
Prepared with Codex

[Manuscript](output/pdf/lambert-sum-complexity.pdf) · [LaTeX](paper/lambert-sum-complexity.tex) · [Verification archive](output/pdf/lambert-sum-complexity-checks.zip) · [Checks](checks/README.md) · [Sources](sources/README.md) · [Review guide](review/README.md)

The paper studies what rationality would force on a selection of exponents. For any fixed $0<\theta<\sqrt{2/\log 2}$ and all large $k$, the selection would realize every binary word on a family of at least $\exp(\theta(\log k)^{3/2})$ equal-sized subsets of at most $k$ prime positions. The tuple of primes can vary with the word.

Even a single membership table would resist approximation after many entries were changed. Proposition 6 allows a sum to mix products over individual blocks of primes with products over two halves. Each term of the second kind may choose its own division into halves.

Theorem 3 extends Hong’s growing prime-factor theorem to bounded signed integer coefficients, including sums equal to zero. For each integer $b\ge 2$, Corollary 4 gives linear independence over $\mathbb Q$ of $1$ and all the sums

$$
L_r=\sum_{\omega(d)=r}\frac{1}{b^d-1},\qquad r=1,2,\ldots.
$$

Here $\omega(d)$ counts distinct prime factors. The exponents in $L_1$ are all prime powers, and those in $L_2$ are all products of powers of two distinct primes. The paper leaves Erdős Problem 257 open.

## Reproduction

From this directory run `python3 tools/build_paper.py` with Python 3.10 or later, pdfLaTeX with New TX fonts and microtype, and Poppler’s `pdfinfo`. The script compares two fresh builds, creates the verification archive twice and replays the packaged checks in isolation. See the [build record](paper/build-record.json).

Project-owned material is distributed under the [Apache License, Version 2.0](../LICENSE). Third-party works retain their own terms.
