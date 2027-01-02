# Carrying in opposite directions in a Lambert sum

For [Hexagon 2701.01014v1](https://hexagonmath.org/2701.01014v1), Lean proves Theorems 1–4 and the two upper box dimension bounds. The proofs use Mathlib and require no additional mathematical inputs.

## Read the statements

[OppositeCarriesChallenge.lean](OppositeCarriesChallenge.lean) imports only Mathlib. It gives the definitions and eleven statements in the order below. [OppositeCarriesSolution.lean](OppositeCarriesSolution.lean) imports the proofs separately. Every name in the table is in the namespace `OppositeCarries`.

| Paper | Lean targets | Claim |
| --- | --- | --- |
| Theorem 1 | [`binary`, `binary_sparse`](OppositeCarries/Threshold.lean) | At sum 1/2 the three minima are 4, 4 and 5. With three copies only an exponentially small fraction of length-m prefixes occur. |
| Theorem 2 | [`threshold`](OppositeCarries/Threshold.lean) | The least limit at 1/b is b² for unrestricted choice and for one digit of advance notice. |
| Theorem 2 | [`intervals`, `universal_iff`, `strategy_iff`](OppositeCarries/Intervals.lean) | The endpoints for each message, the intersection of all the intervals and a single rule for each common target. |
| Theorem 3 | [`uniform_bounds`](OppositeCarries/Covers.lean) | For D < b², at scale b^(−m) one constant depending only on b bounds both covering numbers by C(b) b^((1−δ_b)m), where δ_b = (b−1)^4/(90 b^6 log b). |
| After Theorem 3 | [`dimensions`](OppositeCarries/Dimension.lean) | Fixing either reading gives upper box dimension at most 1−δ_b for the other. |
| Theorem 4 | [`online_all`, `unit_online`, `online_minima`](OppositeCarries/Online.lean) | Immediate choice requires b²+b−1 for the full common interval at b². At 1/b the minimum is b²+b−2 or b²+b−1, with exact values 5, 11 and 19 in bases 2, 3 and 4. |

## Match the two readings

A row is a sequence of natural numbers. The first three entries at indices 0, 1 and 2 are zero. The function `value` sums the multiplicities divided by b^n−1. The [series argument](OppositeCarries/Series.lean) proves convergence and identifies the ordinary sum with the weighted sum of divisor counts. In the [other direction](OppositeCarries/Carry.lean), `read` takes the remainder after division by b and passes the quotient to the next column. A word begins at column 3, so a word of length m is one residue modulo b^m.

The definition `Strategy b D k x` requires a single rule that realizes x for every message. If two messages agree through column n+k, the rule must give the same multiplicity at column n. Thus k = 0 means an immediate choice. In `intervals` the lower endpoint uses multiplicities below b, and the upper endpoint uses multiplicities at least D+1−b. In either range only one choice gives the requested residue. The [finite obstructions](OppositeCarries/Finite.lean) are proved in Lean.

## Where the saving comes from

The [exchange](OppositeCarries/Exchange.lean) changes a four-place pattern while preserving both finite totals. Among representatives with those totals, one maximizing the sum of multiplicities omits that pattern. The difficulty is retaining this saving after one reading has been fixed. The [recovery proof](OppositeCarries/Recovery.lean) uses carries at interval boundaries to recover digits omitted from the record. The [encoding](OppositeCarries/Encode.lean) and [growth estimate](OppositeCarries/Growth.lean) then give the same exponent in both directions.

For exact readings the covering numbers count prefixes on the message side and closed intervals on the real side. The dimension is the upper limit of the logarithm of this number divided by m log b. An empty set has dimension zero under Lean's convention for log 0.

The selection leaves out the exceptional-set and digit-frequency results of Section 7, the classification of four-place coincidences, worked examples and earlier results on normal expansions. The single-target cases for b ≥ 5 remain open.

## Reproduce the checks

Use Lean and Mathlib 4.36.0 with the pinned Lake manifest. Run the following commands in this directory with leanexport and Comparator available.

```sh
lake --wfail build OppositeCarriesSolution
sh compare.sh
```

The eleven placeholders are confined to the independent statement module. [The configuration](comparator.json) lists the targets and the permitted axioms `propext`, `Classical.choice` and `Quot.sound`. For the release we audit each target and replay both exports with Lean, con-ron and NanoDa on a second machine. See [NOTICE](NOTICE) for attribution of the series and tail estimates.
