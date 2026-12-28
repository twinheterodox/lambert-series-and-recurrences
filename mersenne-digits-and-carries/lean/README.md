# Binary digits and integer carries in Mersenne subsums

[Manuscript on Hexagon](https://hexagonmath.org/2612.09502v1) · [Statements and definitions](CarriesChallenge.lean) · [Solution](CarriesSolution.lean)

For a set A of positive integers, let x be the sum of 1/(2^d − 1) over d in A. Write F(n) for the number of divisors of n in A. The proofs relate three observations of the same set A — the binary digits of x, the residues of F on ordinary integers and the phase at a random profinite integer.

## Five checked statements

| Paper | Lean declaration in Carries | Extra hypothesis |
| --- | --- | --- |
| Theorem 1 for distinct nonnegative offsets | [prescribed_digits](Carries/First.lean) | None |
| Theorem 2 | [rational_huge](Carries/Second.lean) | KMY |
| Theorem 3 | [realize_phase](Carries/Third.lean) | None |
| Theorem 4, (1) equivalent to (2) | [carry_iff_table](Carries/Fourth.lean) | KMY |
| Section 7.3, Liouville example | [huge_liouville](Carries/IntegralCarry.lean) | KMY |

1. **Digits and counts.** Given any rational target r and prescribed membership through D, a single infinite A makes x Liouville and the mean of the fractional parts of 2^m(x − r) tend to zero. The digits agree on a set of density one, using terminating digits for dyadic r. The sum of 1/p over selected primes diverges. For every h and positive a and b, any starting residue modulo a and any h count residues modulo b at distinct nonnegative offsets occur together with frequency 1/(a b^h). This gives every consecutive word with frequency 1/b^h.
2. **Large contributions.** If x is rational and A is infinite, fix any c and C positive, cutoff J and positive number k. For a set of starts m of density one there are k distinct offsets j above J with F(m+j) greater than C times 2^(cj). The offsets can depend on m.
3. **Realizing a phase.** Let U have Haar probability on the [profinite integers](Carries/Definitions.lean). A measurable circle function Z with Z(U+1) = 2Z(U) almost surely can be realized away from any forbidden set having finite count almost surely. The selection is infinite and has density zero, x is Liouville, F(U) is finite almost surely and the circle cost is integrable. The circle series converges absolutely almost surely to Z(U). The empirical pairs of ordinary cuts and phases converge weakly to the law of (U,Z(U)), tested against every continuous real function.
4. **Integer carries.** Let b be an integer at least two. Let T be a measurable integer function whose values on a set of full measure are determined by divisibility. There are a positive integer q and a measurable integer H with H(U+1) = b H(U) − q T(U+1) almost surely if and only if T is almost surely an integer combination of the tests d ∣ U for d dividing some fixed positive M. No moment hypothesis on T is required.
5. **How far the large counts go.** An infinite selection of density zero can have all the large counts in Theorem 2 and still give a Liouville sum. Its count is finite almost surely, its random circle series sums to zero almost surely, and ordinary cuts and phases converge jointly to the graph of zero.

## Where the second moment enters

[Carries.KMY](Carries/Definitions.lean) is a hypothesis of three statements. For integers Q > 1 and L > 0, take widths w(d) with 0 ≤ 2d w(d) ≤ 1 for 1 ≤ d ≤ Q. At x, count all reduced rationals of denominator d ≤ Q at distance strictly less than w(d). Suppose this count is constant on each open cell of the uniform grid of L cells in (0,1). If t is the mean of the cell counts, their mean square is at most t + C t√t + t² for one absolute C > 0.

This is the ε = 1/2 case of [Koukoulopoulos, Maynard and Yang, Theorem 2 and the remark on page 3](https://arxiv.org/pdf/2404.14628v2#page=3), with ψ(d) = d w(d). The equal cell lengths and null endpoints identify the two averages with the integrals. Adding the square of the mean to the variance bound gives the stated form. The coefficient of t matters for small t.

Lean proves the transfer to [visits](Carries/VisitMass.lean) and the [isolation argument](Carries/Isolation.lean) used in the carry classification. It also proves the [logarithmic sampling bound](Carries/HarmonicTransfer.lean) directly. The example uses phase realization without requiring the separate atom corollary.

The selection leaves out negative offsets with invalid starts omitted, the block residue criterion in Theorem 4 (3), the alternative expansion ending in ones, the disjoint union counterexample and the separate atom corollary. The irrationality problem for arbitrary infinite subsums remains open.

## Checking and attribution

With Lean 4.36.0, the pinned dependencies, leanexport and Comparator available, run these commands from this directory.

```sh
lake exe cache get
lake --wfail build CarriesSolution
sh compare.sh
```

[Comparator](comparator.json) checks all five statements against the solution. Only the separate statement file uses proof placeholders. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

See [LICENSE](LICENSE) for the Apache 2.0 terms and [formalization.yaml](formalization.yaml) for sources and AI assistance.
