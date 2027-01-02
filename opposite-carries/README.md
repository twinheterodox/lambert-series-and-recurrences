# Carrying in opposite directions in a Lambert sum

**twinheterodox**<br>
Prepared with Codex

[Paper](output/pdf/opposite-carries.pdf) · [LaTeX](paper/opposite-carries.tex) · [Verification archive](output/pdf/opposite-carries-checks.zip) · [Checks](checks/README.md) · [Sources](sources/README.md) · [Review guide](review/README.md) · [Lean proofs](https://github.com/twinheterodox/lambert-series-and-recurrences/blob/b93ada777623495aa40abe183d7ee699d7e8ea38/opposite-carries/lean/README.md)

Can we make exactly $1/2$ by adding copies of $1/7,1/15,1/31,\ldots$? Taking every fraction once falls short. Allowing two copies of each suffices. With up to three copies, [we proved earlier](https://hexagonmath.org/2701.00912v1) that there are uncountably many ways to make the selected fractions sum to exactly $1/2$.

Write the selected fractions in binary. Each copy of $1/7$, for instance, puts a one in columns 3, 6, 9 and every subsequent multiple of 3.

In ordinary addition, each pair of ones sends a one to the left. Start again with the same column counts, begin in column 3 and send every pair to the **right**. Read the leftover bits in the order they are produced.

**Can those bits spell any prescribed infinite message while the ordinary sum stays exactly one half?** Yes. How many copies of each fraction we need depends on how much of the message we can see when we make each choice.

| Message available when choosing the next multiplicity | Minimum allowance per fraction |
| --- | ---: |
| Entire message | 4 |
| Through the next bit | 4 |
| Through the current bit | 5 |

With only three copies, the proportion of attainable initial strings of length $m$ tends to zero exponentially. With four copies, for almost every message and all sufficiently large $m$, every representation uses all four at more than $m/75000$ of the first $m$ positions. The same bound holds for the number skipped.

## An example

In the order of the fractions, start with multiplicities $2,1,2,4,1,2$. The counts before carrying are $2,1,2,6,1,3$. Column 6 has four ones from $1/63$ and two from $1/7$. Sending pairs right produces the message prefix **001101**.

[Section 2.3](output/pdf/opposite-carries.pdf#page=6) constructs the infinite continuation for the message with all later bits zero. The same prefix of message bits followed by a one calls for a different sixth choice under that rule. [Section 3](output/pdf/opposite-carries.pdf#page=7) proves that no rule using only the bits already received can always succeed with four copies.

## Other bases

Write $a_n$ for the number of copies of $1/(b^n-1)$ for $n\ge3$. The ordinary sum is

$$ S(a)=\sum_{n\ge3}\frac{a_n}{b^n-1}. $$

The message comes from carrying the same column counts toward increasing indices in base $b$. The first digit is the units digit when we read the message as a residue.

- **Theorems 2 and 3.** At ordinary sum $1/b$, exactly $b^2$ copies per fraction are necessary and sufficient for every message. One future digit suffices. At or above that threshold the real sums for each message form a closed interval with explicit endpoints. Below it, prescribing either reading leaves the other with upper box dimension bounded away from one uniformly in the prescribed value.
- **Theorem 4.** With no future digit, $b^2+b-1$ copies are necessary and sufficient for a rule that works across the entire common interval from Theorem 2 at the threshold. For the single target $1/b$ the minimum lies between $b^2+b-2$ and $b^2+b-1$ inclusive. The larger value is necessary in bases 2, 3 and 4. The [obstruction tables](output/pdf/opposite-carries.pdf#page=8) show how the indicated prefixes defeat any rule that must handle every continuation.

| Base | Ordinary sum | Message prefix, in arrival order | Minimum copies without advance notice |
| ---: | ---: | --- | ---: |
| 2 | $1/2$ | 001101 | 5 |
| 3 | $1/3$ | 010021 | 11 |
| 4 | $1/4$ | 02032220112 | 19 |

The paper leaves the choice between the two bounds open for $b\ge5$ at the single target $1/b$.

### Counting at the threshold

Theorem 3 gives the saving $\delta_b=(b-1)^4/(90b^6\log b)$ below the threshold. Its proof uses an explicit [sequential decoder](output/pdf/opposite-carries.pdf#page=11) to recover omitted digits after either reading has been prescribed. At $D=b^2$, Corollary 9 gives an explicit Hausdorff dimension bound for the exceptional values of the other reading when extreme multiplicities are rare.

The proof uses finite column counts, elementary congruences and an encoding of the carries. It imposes no primality restriction on the base. The single-copy irrationality question in [Erdős Problem 257](https://www.erdosproblems.com/257) remains open.

## Lean verification

Eleven Lean statements cover Theorems 1–4 and the two upper box dimension bounds following Theorem 3. The proofs include the counting argument and the finite obstructions in bases 2, 3 and 4. They use no additional mathematical assumptions. Comparator and an independent replay checked each statement.

The exceptional-set and frequency results in Section 7, the classification of four-position coincidences and the examples remain outside this verification.

## Reproduction

In this directory run

~~~sh
python3 -B tools/build_paper.py
~~~

Use Python 3.10 or later, ReportLab, pdfLaTeX with New TX fonts, microtype and booktabs, and Poppler's pdfinfo. The script generates the diagram, compares two clean PDF builds, reproduces the archive twice and replays its checks. See the [build record](paper/build-record.json). To use pdfLaTeX directly, leave [diagram.pdf](paper/diagram.pdf) next to the source and compile three times from the paper directory.

[Verification alone](checks/README.md) uses only the standard library. Project-owned material is available under the [Apache License, Version 2.0](../LICENSE). Cited works retain their own terms.
