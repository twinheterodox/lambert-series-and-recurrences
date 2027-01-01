# Erdős Problem 257 in all sufficiently large bases

**twinheterodox**<br>
Prepared with Codex

[Manuscript](output/pdf/erdos-257-large-bases.pdf) · [LaTeX](paper/erdos-257-large-bases.tex) · [Verification archive](output/pdf/erdos-257-large-bases-checks.zip) · [Checks](checks/README.md) · [Sources](sources/README.md) · [Review guide](review/README.md) · [Lean proofs](https://github.com/twinheterodox/lambert-series-and-recurrences/blob/346c3a510197b4111e43a2cfbbc0268cff312add/erdos-257-large-bases/lean/README.md)

Choose every second term from $1/b,1/b^2,1/b^3,\ldots$ and the sum is rational. What happens if we subtract one from every denominator?

**Theorem 1.** There is an absolute constant $B$ such that for every integer $b>B$ and every infinite set $A$ of positive integers,

$$
\sum_{d\in A}\frac{1}{b^d-1}\notin\mathbb Q.
$$

The same conclusion holds with up to $M$ copies of each term whenever $b>BM$. Section 8 shows that $b$ copies suffice to represent every real number between zero and the total of all the copies. In particular $1/b$ has an infinite representation. The proof gives the order of growth of the least number of copies needed for an infinite rational sum.

**Theorem 2.** Even allowing up to $b$ copies of each term, an infinite selection with rational sum must contain many distinct exponents with the same number of prime factors. For some fixed positive integers $c,h$ and arbitrarily large $x$, at least

$$
x\exp\bigl(-C(\log\log x)^2\bigr)
$$

selected exponents in $(x/2,x]$ have the form $c p_1\cdots p_h$ with distinct primes $p_i>x^\beta$. The constants $C,\beta>0$ and the upper bounds on $c,h$ are absolute. The pair $(c,h)$ may depend on the selection but stays fixed along the sequence of intervals. These exponents all have exactly $\Omega(c)+h$ prime factors counted with multiplicity.

**Corollary 10.** Let $H$ be a set of integers above an absolute cutoff with $O(x^{1-\delta})$ members up to $x$ for some $\delta>0$. In every integer base $b\ge2$, every infinite selection from the exponents divisible by some member of $H$ has irrational sum, even with up to $b$ copies per term. Finitely many exceptional exponents are harmless. For instance, take the union of the multiples of $n^2+1$ over every sufficiently large $n$.

**Base two remains open.** [Erdős Problem 257](https://www.erdosproblems.com/257) asks about arbitrary infinite selections with one copy per term in this base. Theorem 2 implies that for some fixed $s$ below an absolute bound, a counterexample must have more than $x^{1-\epsilon}$ exponents with exactly $s$ prime factors in $(x/2,x]$ for every $\epsilon>0$ and arbitrarily large $x$.

The proof of the large-base assertion is elementary. Appendix A proves the required sieve estimates. The manuscript gives no useful numerical cutoff.

## Lean

Lean proves convergence and both main theorems, including the sieve estimates. For Theorem 1 the same constant works for every multiplicity bound $M$. This gives both the single-copy result and the bound of $\lfloor\delta b\rfloor$ copies. For Theorem 2 the pair $(c,h)$ stays fixed along the sequence of intervals, and the count is of distinct exponents. One value of $s$ works for every $\epsilon>0$ in the abstract.

Comparator and an independent replay checked six statements. The additional packing assertion of Proposition 9, Corollary 10, the limit superior refinements, examples, historical comparisons and Section 8 are outside this verification.

## Reproduction

From this directory run

~~~sh
python3 -B tools/build_paper.py
~~~

Use Python 3.10 or later, ReportLab, pdfLaTeX with New TX fonts and microtype, and Poppler's pdfinfo. The [build record](paper/build-record.json) lists the versions used and the file digests. The script regenerates the diagram, compares two clean builds and two copies of the archive, and replays the archived checks in a temporary directory. The finite checks alone use only the Python standard library.

For a direct TeX build, keep [diagram.pdf](paper/diagram.pdf) alongside the main TeX file and run pdfLaTeX three times from the paper directory. Use the build script for byte comparisons.

Project-owned material is distributed under the [Apache License, Version 2.0](../LICENSE). Third-party sources retain their own terms.
