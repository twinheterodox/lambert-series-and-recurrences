# Review guide

An independent AI audit on 27 December 2026 found no proof gap in the three theorems, Lemma 4 or Proposition 5 of the 16-page draft. It identified two corrections to the introduction. The [revised manuscript](../output/pdf/lambert-sum-complexity.pdf) explains why different selections have different sums, gives a signed example with value zero and states that the earlier theorem on ordered words requires each color to occur on infinitely many primes.

The revision adds Corollary 4 on linear independence, renumbers the lemma as Lemma 5 and incorporates the auditor’s stronger mixed decomposition argument as Proposition 6. The revised statements and proofs have not had a second independent audit. No formal verification is claimed. The [checks](../checks/README.md) cover finite examples, including cancellation, two rows with a shared integer and restrictions that cross the divisions used in the summands. The [build record](../paper/build-record.json) identifies the reproducible files.

## Points to check

1. **Early coincidences.** Check that discarded strings can occur in the full preimage count. The two bounds on a fibre have different uses. The proof of late separation must allow arbitrarily large incoming lower coefficients.
2. **Two specializations.** The prime progression argument permits arbitrarily large primes. Only the signed theorem needs a controlled modulus. Check the bound on forbidden roots and the order of choices for each.
3. **Counting.** The remaining cofactor is common within a fibre. Check that projection preserves the separate divisions, that the polynomial count includes both types of summands and the changed entries, and that it bounds limits even when individual summands diverge.
4. **Two subset sizes.** Check the roots of unity formula when the division of a balanced term crosses the fixed halves. Summing over pairs of totals costs at most $(k+1)^4$ in the number of terms and $(k+1)^2$ in the number of changes.
5. **Signs.** Scrutinize the common progression in the initial witness proof, the passage between two successive matching levels and the slot marginals. The same cofactor must work for every trial in a column.
6. **Determinant.** Check the varying slopes, the order of the two tail cutoffs and the dimension bound, which counts the same partitions in every trial.

See the [reading guide](../sources/README.md) for the scope of the external inputs.
