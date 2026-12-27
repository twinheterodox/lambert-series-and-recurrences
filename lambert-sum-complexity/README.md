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

## Lean

The [Lean formalization](https://github.com/twinheterodox/lambert-series-and-recurrences/blob/395dcfc64f7e26293a26501ea4bf1568b9247baa/lambert-sum-complexity/lean/README.md) proves Theorems 1 and 2 and the consequence for ordered colors assuming that primes contain arithmetic progressions of every finite length with positive common difference. This input follows from [Green and Tao, Theorem 1.1](https://doi.org/10.4007/annals.2008.167.481). The signed support theorem and both independence results in Corollary 4 are proved as stated.

The proof uses parts of [Hong’s Lean certificate](https://doi.org/10.5281/zenodo.25645461) under CC BY 4.0. See [the credits](lean/NOTICE) for the adaptations. The selection excludes Proposition 6 on mixed decompositions and tensor bounds, the limsup restatement and the examples.

## Reproduction

From this directory run `python3 tools/build_paper.py` with Python 3.10 or later, pdfLaTeX with New TX fonts and microtype, and Poppler’s `pdfinfo`. The script compares two fresh builds, creates the verification archive twice and replays the packaged checks in isolation. See the [build record](paper/build-record.json).

Project-owned material is distributed under the [Apache License, Version 2.0](../LICENSE). Third-party works retain their own terms.
