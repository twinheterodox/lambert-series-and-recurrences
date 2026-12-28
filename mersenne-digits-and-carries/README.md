# Binary digits and integer carries in Mersenne subsums

**twinheterodox**<br>
Prepared with Codex

[Manuscript](output/pdf/mersenne-digits-and-carries.pdf) · [LaTeX](paper/mersenne-digits-and-carries.tex) · [Verification archive](output/pdf/mersenne-digits-and-carries-checks.zip) · [Checks](checks/README.md) · [Sources](sources/README.md) · [Review guide](review/README.md)

Given any rational number, we construct a Liouville sum of distinct terms $1/(2^d-1)$ whose fractional binary digits agree with the target on a set of natural density one. The choice of terms up to any finite bound can be prescribed in advance. Our construction also ensures that the reciprocals of the primes among the chosen exponents have divergent sum and that the divisor counts at distinct fixed offsets become independent uniform residues modulo every fixed positive integer. For dyadic rationals Theorem 1 uses terminating expansions. Section 3.5 separately treats a tail of ones.

In the random divisibility model, Theorem 4 characterizes the integer counts determined by prime valuations that admit an exact integer carry after multiplication by a fixed positive integer. Precisely those counts determined by finitely many divisibility tests qualify. The proof requires no moment bound.

Theorem 3 realizes every measurable phase compatible with doubling. Section 4.4 shows that cancellation of two phases in the random model can coexist with failure of the ordinary phases of the union to have any limiting distribution.

Section 7.3 gives a Liouville example meeting all the large-tail requirements of Theorem 2. Its shifted fractional parts approach zero in circle distance in probability, yet no positive integer multiplier makes the remainder integral at even one ordinary cut. Erdős Problem 257 remains open.

## Lean

The [Lean formalization](https://github.com/twinheterodox/lambert-series-and-recurrences/blob/2651d7943fc077c828f532efdeff18499d339cd5/mersenne-digits-and-carries/lean/README.md) proves Theorem 1 for distinct nonnegative offsets, including every consecutive word, and Theorem 3 as stated. Theorem 2, the equivalence of (1) and (2) in Theorem 4 and the Liouville example in §7.3 use one explicit second moment hypothesis for reduced rational counts on a uniform grid. It follows from [Koukoulopoulos, Maynard and Yang, Theorem 2 and the following remark](https://arxiv.org/pdf/2404.14628v2#page=3) at ε = 1/2. Lean proves the transfer to valuation events.

The selection excludes negative offsets, the block residue criterion, the alternative dyadic expansion, the union counterexample and the separate atom corollary.

## Reproduction

From this directory run `python3 tools/build_paper.py` with Python 3.10 or later, pdfLaTeX with New TX fonts and microtype, and Poppler’s `pdfinfo`. The script compares two fresh builds, creates the verification archive twice and replays the packaged checks in isolation. See the [build record](paper/build-record.json).

Project-owned material is distributed under the [Apache License, Version 2.0](../LICENSE). Third-party works retain their own terms.
