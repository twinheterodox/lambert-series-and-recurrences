# Review guide

On 1 January 2027 an AI reviewer independently audited the mathematics, exposition and finite calculations of the original 12-page manuscript. The reviewer proposed the five-band proof and decoder, the base-three and base-four certificates, and the Hausdorff dimension bound.

The same reviewer checked the 14-page revision that day and found no mathematical gaps. A second derivation of Lemma 8 led to an alternative decoder that recovered all 176,640 erased digits across 18,048 test records. These figures come from the reviewer's own tests, separate from the [packaged checks](../checks/README.md).

## Lean verification

Eleven [Lean statements](https://github.com/twinheterodox/lambert-series-and-recurrences/blob/b93ada777623495aa40abe183d7ee699d7e8ea38/opposite-carries/lean/README.md) cover Theorems 1–4 and the two upper box dimension bounds following Theorem 3. The proofs include the counting argument and the finite obstructions in bases 2, 3 and 4. They use no additional mathematical assumptions. Comparator and an independent replay checked each statement.

The exceptional-set and frequency results in Section 7, the classification of four-position coincidences and the examples remain outside this verification.

## What to check in the revision

1. **Two readings.** Check the indexing from column 3 and the terminating ordinary binary convention. In the reverse recursion, subtract each earlier choice including its contributions at all later multiples. The first six incoming ordinary carries in the diagram depend on the exact infinite sum.
2. **Endpoints and overlap.** Compare at the first difference to prove minimality. For adjacent allowed digits the two relevant next digits add to $b-1$ at cap $b^2$. For larger caps the additional contribution is bounded using a competitor for the minimum. Check (10) at $n=3$ and the claim that the switch uses only the first two remaining message digits. The diagram and column-eight example use the same choices as in the first draft.
3. **Section 3.** Separate the all-target rule from the single target $1/b$. With no preview the choices already made are the same for every continuation. Verify the strict bounds in (13) and the interval length less than $b$. The three obstruction tables can be checked directly from the displayed message prefixes and the recurrence. The individual messages can still be encoded with preview.
4. **Sections 4 and 5.** All four-position exchanges must preserve both truncated totals. Check the full count of discarded patterns and the characterization by the polynomial with roots $b$ and $1/b$. In the five bands, work backwards from possible divisors of the target. Values below the sources and in $B_4$ are fixed. Intervening gaps may change but cannot supply a variable input to the target. Check that the two windows per thirty columns are disjoint. Lemma 8 gives a sequential decoder in both directions. Vary just one high digit at a time, including the case when a later image lands at the saved position itself.
5. **Section 6.** Choose the representative in the finite problem before recording its carry list. The exchange preserves the truncated integers, but may change the carry list and the infinite ordinary sum. The strict inequality $-\log(1-f_b)>f_b$ absorbs the carry cost with the displayed exponent. The remaining truncation costs are polynomial.
6. **Section 7.** Both conclusions use uniform finite counts after translating by the contribution of the marked positions. Check the distinction between dropping late multiplicities here and truncating late columns in §6. Summing powers of diameters controls the Hausdorff dimension of the limsup set, with a common initial length for all representations of a nonexceptional pair. No upper box dimension claim is made for that exceptional set.

[Paper](../output/pdf/opposite-carries.pdf) · [Finite checks](../checks/README.md) · [Source guide](../sources/README.md)
