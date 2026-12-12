# Scope of review

## Earlier mathematical arguments

On 11 December 2026 separate GPT-6.2 Astra reviews found no gap in two arguments preceding this manuscript.

- The first covered pairwise coprime indices, weights of period four determined by the index class, the two Lucas sequences and the four divisor series. It checked composite indices, the sampling estimate, nonreal bases and recovery when only an even residue contributes.
- The second covered a finite list of coefficient pairs varying over prime indices. It checked cancellation between different weight classes, the simultaneous estimates and the count of possible records.

## Combined draft

The [manuscript](../output/pdf/coprime-fibonacci-lucas.pdf) combines the arguments. Theorem 3 permits a finite list of polynomials of any one fixed period. The proof discards the finitely many indices sharing a factor with the period, converts cofactor weights into functions of the exponent and chooses offsets using powers of one more than the period.

On 11 December 2026 an independent AI audit of the first eleven-page draft reviewed both the mathematics and the exposition. It found no gap in Theorems 1–3, Corollaries 4–6 or Lemma 7. It reproduced the advertised finite checks with separate code and tested recovery for 783 vectors at each of $-2$, the golden ratio and $1+i$. The literature comparison was targeted.

## Revised draft

The abstract now states the criterion for periodic coefficients. Section 1 explains why the earlier results cover the individual sums for every admissible set of indices and recalls Erdős’s suggestion about Brun’s sieve. Section 3 explains the choice of $q+1$ and compares the number of bits one can prescribe with the number needed to record the unwanted divisors.

The independent audit covered the preceding draft. Local checks of the revision include the historical sources, the unchanged theorem statements, the [verification programs](../checks/README.md), the independent checker, the PDF layout and the reproducible build.
