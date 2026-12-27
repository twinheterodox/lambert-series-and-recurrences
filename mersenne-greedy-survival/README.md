# The Mersenne subsum test at every polynomial depth

**twinheterodox**<br>
Prepared with Codex

[Read the paper](output/pdf/mersenne-greedy-survival.pdf) · [LaTeX source](paper/mersenne-greedy-survival.tex) · [Verification archive](output/pdf/mersenne-greedy-survival-checks.zip) · [Exact checks](checks/README.md) · [Sources](sources/README.md) · [Review guide](review/README.md)

Can you make $2^{-32}$ by adding distinct terms from $1,1/3,1/7,1/15,\ldots$? The first 32 terms are too large. Skipping the next one leaves too little in the tail. At every step there is at most one way to continue.

**The first $2^{60}$ decisions all work.** A certificate with 58 rows rules out a first failure anywhere in this range. The same calculation works for every $2^{-k}$ with $k\ge32$.

## How much does a long run tell us?

Let $E$ be the sum of the whole series. Choose a reduced fraction uniformly among those in $[0,E]$ of denominator at most $Q$. We can restrict to even denominators, so that success forever would give an infinite rational subsum.

For any fixed $B>1$, the fraction of targets that pass the first $\lfloor(\log_2 Q)^B\rfloor$ steps tends to

$$
\frac{1}{E}=0.622395\ldots,\qquad E=\sum_{n\ge 1}\frac{1}{2^n-1}.
$$

[Hong](https://hexagonmath.org/2612.04767v1) obtained the limit for powers below $5/2$. The paper proves it for every fixed power greater than one. The depth can thus grow as any polynomial in the bit length of the denominator bound.

- **Theorem 1** gives counts after any prescribed initial decisions. At most $Q^{1-1/B+o(1)}$ exact denominators in $[Q/2,Q]$ need to be excepted.
- **Theorem 2** treats the two sequences of denominators $2(2^D-1)$ and $2(2^D+1)$ for every sufficiently large $D$. Their expansions repeatedly use the same bits.
- **Theorem 3** gives a common run of consecutive odd numerators for both signs, with the same prescribed initial decisions for every target in the run.
- **Proposition 15** shows that tiny changes in the weights preserve these finite estimates while allowing either answer to the infinite question.

[Erdős Problem 257](https://www.erdosproblems.com/257) remains open. The targets in the counting theorems vary with the denominator bound.

## Choosing how a run begins

Take 1, skip $1/3$, take $1/7$. Every odd numerator from **155617 to 155935** starts this way over both 131070 and 131074. All 320 fractions pass through step 256.

More generally, fix $0<\beta<\alpha<1$. At sufficiently large $D$, prescribe any $r\le D^\alpha$ initial decisions. For either sign the targets

$$
\frac{a+2h}{2(2^D\pm 1)},\qquad |h|\le 2^{h_0},
$$

can all follow those decisions and pass through $\lfloor D^B\rfloor$ steps, with the same odd center $a$. Here $h$ is integral and $1\le h_0\le \lceil D^\beta\rceil$ is an integer.

Only $r+h_0D^{o(1)}$ of the $D+2$ bits of $a$ need to be specified. Keep the protected beginning and the final one fixed. Among the intervening bits, fill every free position arbitrarily and even change up to $h_0$ of the specified bits. The entire run still works. One choice has at most $r+h_0D^{o(1)}$ ones and gives both central fractions in lowest terms. Other choices can lose coprimality.

## Lean

The [Lean formalization](https://github.com/twinheterodox/lambert-series-and-recurrences/blob/3375a5d721b6b6e7259a9d5ef6159085fbb63e98/mersenne-greedy-survival/lean/README.md) establishes five results without extra hypotheses. The fraction of successes tends to $1/E$ for all or even denominators up to $Q$, for almost every exact denominator and along both sequences $2(2^D\pm1)$. Lean also proves the common run with prescribed decisions and a coprime center, and checks the certificate through step $2^{60}$ for every $2^{-k}$ with $k\ge32$.

The quantitative local estimates, translated and extended families, sparsity and stability of the center, the smaller center for an all-skip prefix, separate corollaries, perturbations and additional numerical examples lie outside this selection.

## Reproduce the paper

From this directory, run

```sh
python3 -I checks/check.py
python3 tools/build_paper.py
```

The first command needs only Python 3.10 or later. The second also uses pdfLaTeX with the New TX fonts and `pdfinfo`. It builds the PDF twice in clean directories, compares two copies of the ZIP and runs the checker after extracting the archive. See the [build record](paper/build-record.json).

Project-owned material is available under the [Apache License, Version 2.0](../LICENSE). The verification archive includes the full license.
