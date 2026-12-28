# Review guide

An independent AI audit on 27 December 2026 reviewed the mathematics and exposition of the ten-page draft. It found no gap in Theorems 1–4 or Lemmas 5–6 and reproduced the original finite checks. It identified two errors in the surrounding discussion. The [revised manuscript](../output/pdf/mersenne-digits-and-carries.pdf) limits the cancellation assertion to the random model and distinguishes terminating dyadic expansions from a tail of ones.

The audit supplied the additional arguments in §§3.5, 4.4 and 7.3. The revised proofs have been checked locally and await an independent second review. The [Lean proof guide](https://github.com/twinheterodox/lambert-series-and-recurrences/blob/2651d7943fc077c828f532efdeff18499d339cd5/mersenne-digits-and-carries/lean/README.md) records five checked statements. Two require no extra hypothesis. The other three use a second moment estimate for reduced rationals. See the guide for the scope of each statement and the exclusions. The [checks](../checks/README.md) cover finite examples. The [build record](../paper/build-record.json) identifies the reproducible files.

## New arguments to check

1. **A tail of ones.** In §3.5 the comparison target can depend on the cut during a transition. Check the two cases for a zero and a full first correction, the uniform cost of the remaining positions and the distance of each target orbit from the digit boundaries. This argument replaces (1).
2. **The union.** In §4.4 the probability of a divisor in a dyadic interval controls the random phase of each block. Compare samples ending at $N_i/2$ and $2N_i$. The construction makes earlier blocks periodic on both samples. Check the averaged error after multiplying by $2^m$ and the simultaneous quantifier over disjoint sets realizing the negative target.
3. **An atom in the limit.** Corollary 7 requires convergence of the full sequence of ordinary laws. Check the logarithmic sampling step, the return to an atom, the integer carry and the exact hypotheses used in §7.2. For the zero target, the large-tail conclusion holds even though the random divisor count is finite almost surely.

## Points to check

1. **Ordinary digits.** The error is a fractional part in $[0,1)$. Inspect the extra unit and the estimate on initial intervals shorter than a full period. Prime insertions belong only to the digit construction.
2. **Circle series.** Check the order of the pool size bound and the forbidden-prime cutoff. Joint weak convergence avoids evaluating a measurable representative at the ordinary integers.
3. **Rare events.** Check the finite-modulus enlargement and the small-mean constant in the quantitative Duffin–Schaeffer estimate. An unspecified multiplicative constant on the linear term would be insufficient.
4. **Integer recurrence.** The two samples are independent given their shared coordinates. The integer tail estimate uses unconditional marginals. Check the passage from resampling a single prime to truncating all valuations.
5. **Real tails.** Logarithmic sampling transfers a finite logarithmic moment to the real series. Natural density in the opposite direction comes from finite periodic tests. The number of offsets is fixed before taking a density limit.

See the [reading guide](../sources/README.md) for the scope of the external inputs.
