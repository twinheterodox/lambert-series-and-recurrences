# Rational subsums for a typical Mersenne shift

**twinheterodox**<br>
Prepared with Codex

[Read the paper](output/pdf/typical-mersenne-shifts.pdf) · [LaTeX source](paper/typical-mersenne-shifts.tex) · [Verification archive](output/pdf/typical-mersenne-shifts-checks.zip) · [Exact checks](checks/README.md) · [Sources](sources/README.md) · [Review guide](review/README.md)

Choose a single number $0<t<2$ and form the list

$$
\frac1{2-t},\quad \frac1{4-t},\quad \frac1{8-t},\quad \frac1{16-t},\quad \ldots
$$

Can infinitely many distinct terms add up to a rational number?

## Two meanings of typical

**Choose a shift uniformly at random.** The answer is yes with probability one. In fact, for almost every $t$, you can obtain all but finitely many of the numbers $1/2,1/4,1/8,\ldots$ this way. More generally, for every positive real $x$ algebraic over $\mathbb Q(t)$, the target $x/2^m$ has a unique representation by infinitely many terms for all sufficiently large $m$. The shift stays fixed. The threshold and the selected terms can depend on the target.

**Choose a shift by narrowing an interval.** However small the interval, it contains a closed interval of positive length throughout which $1/2$ is impossible. Inside that one, we can exclude $1/4$, and so on through all positive rationals. On a dense countable intersection of open sets of shifts, every infinite subsum is transcendental over $\mathbb Q(t)$.

The shifts with no infinite rational subsum have measure zero and Hausdorff dimension **exactly $1/2$ in every open subinterval**.

Any one term generates $\mathbb Q(t)$, so this field always contains all the finite sums. At $t=1$ it is precisely the rational numbers. The results leave [Erdős Problem 257](https://www.erdosproblems.com/257) open.

## The results

- **Theorem 1** gives the measure, category and dimension statements.
- **Theorem 2** measures the probability that a uniformly chosen shift fails at a late halving. For $2^{-m}$ alone the probability is asymptotic to $(18/35)4^{-m}$. For at least one of $2^{-m},2^{-m-1},\ldots$ it is asymptotic to $(24/35)4^{-m}$.
- **Section 3.3** describes where failures occur. A single shrinking interval just to the left of $3/2$ accounts for a limiting share of $35/48$ (about 73%) of failures at $2^{-m}$. The result leaves open what happens at the point $3/2$ itself.
- **Theorem 3** gives an exact Hausdorff measure test. For weights $2^{-n}/(1-tb^{-n})$ with fixed $b>1$ and $0<t<b$, the dimension becomes $1/(1+\log_2 b)$.
- **Corollary 6** makes each generic conclusion simultaneous over all transcendental shifts in $(0,2)$ algebraic over $\mathbb Q(t)$.

## Lean

The [Lean formalization](https://github.com/twinheterodox/lambert-series-and-recurrences/blob/45995fba776466e010fc395aaee04ac076e79ef3/typical-mersenne-shifts/lean/README.md) proves Theorems 1 and 2 without additional hypotheses. It establishes the almost everywhere and residual conclusions, all four local dimensions and both failure probabilities. For each $0<d<1/2$, the proof constructs a map with a Hölder continuous inverse of exponent $d$. This gives the lower bound on dimension.

The general gauge theorem, other bases and ground fields, changes of generator, the conditional distribution of the first failure and numerical examples are outside this selection.

## Reproduce the draft

Run these commands in this directory.

```sh
python3 -I checks/check.py
python3 tools/build_paper.py
```

The builder uses Python 3.9 or later, pdfLaTeX with the New TX fonts and the packages in the [preamble](paper/typical-mersenne-shifts.tex), and Poppler’s `pdfinfo`. It compiles in two fresh directories, compares both PDFs and both verification archives byte for byte, then runs the checks from the extracted archive. The [build record](paper/build-record.json) gives the compiler, page count and file hashes.

Project-owned material is available under the [Apache License, Version 2.0](../LICENSE). Third-party works retain their own terms.

