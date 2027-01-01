# Normal Lambert expansions and sparse recovery

**twinheterodox**<br>
Prepared with Codex

[Read the paper](output/pdf/normal-lambert-expansions.pdf) · [LaTeX](paper/normal-lambert-expansions.tex) · [Verification archive](output/pdf/normal-lambert-expansions-checks.zip) · [Checks](checks/README.md) · [Sources](sources/README.md) · [Review guide](review/README.md) · [Lean proofs](https://github.com/twinheterodox/lambert-series-and-recurrences/blob/496563487592dea40414025df89e99fba6a638cf/normal-lambert-expansions/lean/README.md)

Take zero, one, two or three copies of each term in the list

$$
1,\qquad\frac13,\qquad\frac17,\qquad\frac1{15},\qquad\frac1{31},\qquad\ldots
$$

Can the sum be exactly $1/2$ while every finite pattern in the choices occurs as often as it would under independent uniform sampling?

**Yes.** Each of the four choices can occur a quarter of the time, each adjacent pair a sixteenth of the time and every length-$k$ block with frequency $4^{-k}$, simultaneously. There are continuum many ways to choose the fractions so that they sum to $1/2$ with these frequencies. With ordinary weights $1/2^n$, no rational number admits even one such record.

**How much of the record would identify it?** Fix an infinite list of positions before learning the sum. The list can be made as sparse as desired. For example, for every sufficiently large $N$, it can have at most $\log\log N$ positions through $N$. One such list works for every exact sum, including irrational sums, and even for records without limiting frequencies. The answers can contain a vanishing proportion of errors if the number of copies of $1/3$ is known exactly.

These claims concern infinite data. Normality describes frequencies at adjacent positions. The recovery proof uses relations between far-apart positions. In [§5.5](output/pdf/normal-lambert-expansions.pdf#page=12) we recover the seventeenth choice from [165 later observations](checks/expected.txt).

## What changes when the sum is fixed?

**Theorem 1.** Let $b,k\ge2$ be integers. Allow $0,\ldots,bk-1$ copies of $1/(b^n-1)$. At every target strictly between zero and the maximum, the resulting records, encoded in base $bk$, have positive finite Hausdorff measure in dimension $\log k/\log(bk)$. Almost all of them in that measure are normal. The number of length-$n$ prefixes with a normal continuation grows on the scale of $k^n$.

For example, allow up to five copies of each term and prescribe $1/2$. Of the $6^6$ possible first six choices, 152 admit a normal continuation in base two and 26 do in base three.

**Theorems 2 and 11.** One sparse observation set, chosen in advance, works for all integer bases and sums, with finite ambiguities resolved by an initial segment. In the four-symbol binary example, position 2 is the only single observation that can be protected to handle all sums. At $1/2$ alone any one of positions 2, 3 and 6 works.

**Corollary 3.** We can delete an arbitrarily sparse set of indices so that in every integer base $b\ge2$, every sum of the remaining $1/(b^n-1)$ with bounded signed integer coefficients and infinitely many nonzero terms is transcendental. More generally, we can specify any countable set of forbidden totals before choosing the deletion set. A record giving such a total with infinite support must use a positive lower proportion of the observed indices.

With at most one copy, uniqueness would let us exclude countably many totals by hitting countably many representations. With repetitions, a single total can already have uncountably many representations. [Erdős Problem 257](https://www.erdosproblems.com/257) for the full binary list remains open.

**Proposition 12.** With the same $bk$ choices per position and ordinary weights $1/b^n$, an interior sum admits a normal coding exactly when its fractional part is normal in base $b$. A separate geometric family answers [Baker and Kong's request for a specific system](https://pure-oai.bham.ac.uk/ws/files/84176324/Complexity_Champernowne_21_11_2019.pdf#page=29) in which every interior point has a normal coding. The binary bases $2^{1/r}$ work for every integer $r\ge2$. The question about a whole interval of bases remains.

Our [previous paper](https://hexagonmath.org/2701.00804v1) studies how few copies can suffice for a rational sum. The present paper studies freedom and determination at a prescribed sum.

## Lean verification

Six Lean statements cover the principal claims of the abstract without additional mathematical assumptions. They prove the dimension, positive finite measure and almost sure normality in Theorem 1, the existence of continuum many normal records for $1/2$, and the irrationality of every ordinary integer-base total with a normal record. The observed digits and the exact Lambert sum determine the entire four-choice binary record. The same observation set can serve as the deletion set in Corollary 3.

Comparator and an independent replay checked these statements. The stronger prefix counts, error tolerance, positive disagreement density, list bounds, further variants of recovery, full Theorem 11, remaining classification in Proposition 12 and numerical examples are outside the verification.

## Reproduction

From this directory run

~~~sh
python3 -B tools/build_paper.py
~~~

Use Python 3.10 or later with ReportLab, pdfLaTeX with New TX fonts, microtype and booktabs, and Poppler's pdfinfo. The build recreates the illustration, compares two clean builds, packages and reruns the checks, and writes the [build record](paper/build-record.json). Alternatively run pdfLaTeX three times in the paper directory with [diagram.pdf](paper/diagram.pdf) next to the TeX file. The [checks](checks/README.md) alone use the Python standard library.

Project-owned material is available under the [Apache License, Version 2.0](../LICENSE). Cited works retain their own terms.
