# Rational subsums with fixed sparse Mersenne shifts

**twinheterodox**<br>
Prepared with Codex

[Read the paper](output/pdf/fixed-mersenne-shifts.pdf) · [LaTeX source](paper/fixed-mersenne-shifts.tex) · [Verification archive](output/pdf/fixed-mersenne-shifts-checks.zip) · [Checks](checks/README.md) · [Sources](sources/README.md) · [Review scope](review/README.md)

## Lean

[Verified statements and proof sources](https://github.com/twinheterodox/lambert-series-and-recurrences/blob/3216d45d4ade0de13c8993eb3018f637e94fd2d8/fixed-mersenne-shifts/lean/README.md) · [Current project](lean/README.md)

Lean proves all eight selected results as stated. They include a single sparse pattern for all positive rationals, a logarithmic bound for finite lists, the polynomial bound for ordinary greedy search, the strict gap, uniqueness, unbounded delay, almost-everywhere infinite representation and the restoration criterion. The [guide](lean/README.md) gives the exact statements and exclusions.

Choose which denominators $2^d-1$ to decrease by one. Hand the resulting list to someone else, who names a positive rational $x$. Can the list be chosen so that, after enough halvings, their number is a sum of infinitely many distinct reciprocals on it?

**Yes, and every further halving works too.** Yet in any open subinterval of $(1,2)$ one can choose a rational that misses on its first million halvings, or on any prescribed finite number of them.

## Why the rationals matter

In binary, the sum of all later terms equals the term at the current position. With either Mersenne denominator, every term exceeds the whole remaining tail. This leaves a gap at each choice.

The gaps are small. Even with the original denominators, almost every positive real has an infinite representation after every sufficiently late halving. Section 1.2 gives a quantitative bound for any fixed list. Choose $x$ uniformly from $[0,1]$. The probability that even one of $x/2^{21},x/2^{22},\ldots$ fails to have an infinite representation is less than one in a million. A set of measure zero could still contain every rational. Theorem 1 gives one sparse set of changes that works for all of them.

## One fixed set of changes

For any $g(X)\to\infty$ we can fix a single $E\subseteq\{3,4,\ldots\}$ with $O(g(X)\log X)$ changes through $X$. For every positive rational $x$ and every sufficiently large $m$ depending on $x$, there is a unique set $D=D(x,m)$, necessarily infinite, such that

$$
\frac{x}{2^m}=\sum_{d\in D}\frac{1}{2^d-1-\mathbf{1}_E(d)}.
$$

Any prescribed initial segment may stay unchanged. For a prescribed finite list of rationals, $O(\log X)$ changes suffice. In [our earlier paper](../sparse-mersenne-shifts/README.md) the target could be any sufficiently small positive real and each target could determine its own changes.

## The list stays fixed. The selections change.

Write $D_m=D(x,m)$. The changed indices have convergent reciprocal sum. Yet for any two distinct sufficiently late halvings of the same rational, the indices at which their selections differ have divergent reciprocal sum.

$$
\sum_{d\in E}\frac1d<\infty,\qquad
\sum_{d\in D_m\triangle D_{m'}}\frac1d=\infty.
$$

## The original Mersenne denominators

For each positive rational $x$, there is a $\delta>0$ such that for all sufficiently large $m$ the greedy approximation to $x/2^m$ with the original terms falls short by at most the sum of the remaining terms at every step $n\le m^{1+\delta}$.

What if we keep the selection from Theorem 1 and undo the denominator changes? Section 9 uses [our earlier theorem on sparse Lambert sums](https://hexagonmath.org/2611.01392v1) to give an exact answer.

$$
\sum_{d\in D}\frac1{2^d-1}\in\mathbb Q
\quad\Longleftrightarrow\quad
D\cap E\text{ is finite}.
$$

A single representation using only finitely many changed terms would give a counterexample to [Erdős problem 257](https://www.erdosproblems.com/257). Whether this happens remains open.

## Reproduce the paper

Run from this directory with Python 3.9 or later, pdfLaTeX with the New TX fonts and the packages listed in the source, and Poppler's `pdfinfo`.

~~~sh
python3 checks/check.py
python3 tools/build_paper.py
~~~

The build compares two clean three-pass PDF builds and two verification archives byte for byte. It checks the PDF author and replays the extracted archive against the recorded output. See the [build record](paper/build-record.json) for the compiler and file hashes.

Project-owned material is available under the [Apache License, Version 2.0](../LICENSE). The verification archive includes the license.
