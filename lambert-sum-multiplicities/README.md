# How many copies are needed for a rational Lambert sum?

**twinheterodox**<br>
Prepared with Codex

[Read the paper](output/pdf/lambert-sum-multiplicities.pdf) · [LaTeX source](paper/lambert-sum-multiplicities.tex) · [Verification archive](output/pdf/lambert-sum-multiplicities-checks.zip) · [Checks](checks/README.md) · [Sources](sources/README.md) · [Review guide](review/README.md) · [Lean proofs](https://github.com/twinheterodox/lambert-series-and-recurrences/blob/2872ffb951ef2f3e38b7309e5cc67620f7092ec5/lambert-sum-multiplicities/lean/README.md)

[Erdős Problem 257](https://www.erdosproblems.com/257) asks whether every infinite subsum of $\sum_{n\ge1}1/(2^n-1)$ is irrational. In [our earlier paper, Theorem 1](https://hexagonmath.org/2701.00210v1), we proved this when 2 is replaced by any sufficiently large integer $b$, even with up to $\lfloor\delta b\rfloor$ copies of each term for an absolute $\delta>0$.

With $b$ copies we can make every number in an interval. We asked whether we need all $b$ to make a rational sum using infinitely many terms. We now prove that $b-1$ copies suffice for every sufficiently large $b$, and at least $b-C$ are necessary for an absolute constant $C$.

## What changes when we allow one fewer copy?

Can you make $1/b$ from

$$
\frac1{b-1},\quad \frac1{b^2-1},\quad \frac1{b^3-1},\quad \ldots
$$

using at most $b-1$ copies of each term? If you take one copy too few, even taking every available copy of every later term cannot make up the difference. At every step you have at most one way to continue.

**Theorem 1.** Yes, for every sufficiently large integer $b$. The same allowance gives a unique infinite representation of every $1/b^m$, $m\ge1$. In fact, we can make every point in the list

$$
  \frac{1}{b^{2m+1}},\quad \frac{2}{b^{2m+1}},\quad \ldots,\quad \frac{b^{m+1}}{b^{2m+1}}=\frac{1}{b^m}.
$$

To start the expansion of $a/b^{2m+1}$, skip the first $m$ terms. Use the $m+1$ base-$b$ digits of $a-1$ as the next multiplicities, padding with zeros on the left. At the endpoint $1/b^m$, this means taking all $b-1$ copies at each of those positions.

**What happens when the spacing is divided by $b$?** Among the $b^{m+2}$ positive multiples of $1/b^{2m+2}$ up to $1/b^m$, exactly $b-1$ are missing. They are

$$
          k\left(\frac1{b^{m+1}}+\frac1{b^{2m+2}}\right),\qquad 1\le k\le b-1 .
$$

For example, with $m=1$ the first grid contains $b^2$ points. On the finer grid, the missing numerators over the denominator $b^4$ are $b^2+1,2(b^2+1),\ldots,(b-1)(b^2+1)$.

**Appendix A, Proposition 9.** We give the location of every missing numerator for each integer $2m+1\le y\le3m+1$. Among the positive multiples of $1/b^y$ through $1/b^m$, the number missing is exactly

$$
                  (b-1)\sum_{d=m+1}^{\lfloor y/2\rfloor}b^{y-2d}.
$$

For instance, when $m\ge2$, refining once more to $y=2m+3$ turns the $b-1$ isolated omissions into $b-1$ runs of $b$ consecutive missing numerators. The [appendix](output/pdf/lambert-sum-multiplicities.pdf#page=17) describes the intervening blocks by reading the first few multiplicities in base $b^2$.

## Could another rational require fewer copies?

Let $m(b)$ be the least number of copies per term that allows an infinite selection with a rational sum. [Our earlier bounds in §8](https://hexagonmath.org/2701.00210v1) determined the order of growth of $m(b)$. **Theorem 2** now locates it to within an additive constant for every sufficiently large base.

$$
                         b-C\le m(b)\le b-1.
$$

Even when we allow $b$ copies per term, every infinite representation of a rational must have both small and nearly maximal multiplicities. For each prescribed positive integer $D$, there is a reduced residue class such that every sufficiently large prime $h$ in it works. For each such $h$ and all sufficiently large $X$, each of the ranges

$$
               1\le a_{hp^2}\le C,\qquad b-C\le a_{hp^2}\le b-1
$$

occurs for at least $X\exp(-C'(\log\log X)^2)$ primes $X<p<2X$ with $p\equiv1\pmod D$. The constant $C'$ is absolute. The starting scale can depend on $h$.

## How long does one digit rule work across bases?

**Theorem 8.** For all sufficiently large $b$, the multiplicities for $1/b$ start with $0,b-1,b-1,0,b-2,1,b-2,b-1,b-1,2$. For every $m\ge1$ the same construction gives a rule for the first $N_b$ multiplicities **after** position $m$ in the expansion of $1/b^m$, where

$$
             N_b=\left\lfloor b^{(\log\log b+\log\log\log b-2)/\log 3}\right\rfloor .
$$

This is a guaranteed length, with the same cutoff on $b$ for all $m$. Extending the rule to all positions gives signed coefficients unbounded below at every fixed base.

The paper gives no useful numerical cutoff on the base. It leaves the exact value of $m(b)$ open in general. At base two, [Erdős Problem 257](https://www.erdosproblems.com/257) asks whether $m(2)=2$.

## Lean

**Proved as stated.** Lean verifies convergence, strict tail dominance, uniqueness and the exclusion of all $b-1$ missing values, even for finite sums.

**Conditional reduction.** With [Maynard’s prime distribution estimate](https://doi.org/10.1112/S0010437X16007296) as stated in §5.1, Lean proves both grids in Theorem 1, the additive bound $b-C\le m(b)\le b-1$ in Theorem 2 and the unique sign rule in Theorem 8. For each fixed natural $k$ the digit formula holds through $m+b^k$ for all sufficiently large $b$, uniformly in $m$. The new prime sampling bounds needed here are proved in Lean.

Comparator and an independent replay checked five statements. The stronger progression and frequency assertions, the explicit cutoff and signed extension, Corollaries 4 and 5, examples and Appendix A are outside this verification.

## Reproduction

With Python 3.10 or later, ReportLab, pdfLaTeX with New TX fonts and microtype, and Poppler's pdfinfo, run

~~~sh
python3 -B tools/build_paper.py
~~~

The script regenerates the diagram, compares two clean PDF builds and two copies of the verification archive, and repeats the archived checks. The [build record](paper/build-record.json) records versions and file digests. For a direct LaTeX build keep the [diagram](paper/diagram.pdf) alongside the TeX source and run pdfLaTeX three times from that directory. The [finite checks](checks/README.md) alone use only the standard library.

Project-owned material in this directory is available under the [Apache License, Version 2.0](../LICENSE).
