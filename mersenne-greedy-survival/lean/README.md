# The Mersenne subsum test at every polynomial depth

[Paper on Hexagon](https://hexagonmath.org/2612.08691v1) · [Statements](SubsumChallenge.lean) · [Solution](SubsumSolution.lean) · [Sources](../sources/README.md)

Start with a target $x$ and try to write it as a sum of distinct terms $1, 1/3, 1/7, 1/15, \ldots$. Subtract each term if the remainder can pay for it. A remainder larger than the sum of all the unused later terms makes success impossible. The predicate `Pass x n` checks this condition at every stage from zero through $n$.

**How often does the test succeed?** Write $E$ for the sum of the entire series. Choose a reduced fraction in $[0,E]$ uniformly from the indicated family. The first three results give the same limiting probability, $1/E$, for every fixed real exponent $B>1$. The fourth result finds many successes in a row. The last checks a single family much farther than one could test by direct iteration.

## Five results proved without additional hypotheses

| Paper | Lean declaration in `Subsum` | Result |
| --- | --- | --- |
| Theorem 1, aggregate limit | [`aggregate_limit`](Subsum/Aggregate.lean) | The proportion tends to 1/E among reduced fractions with denominator at most Q, with either all or only even denominators. The depth is ⌊(log₂ Q)ᴮ⌋. |
| Theorem 1, exact denominators | [`almost_every`](Subsum/Almost.lean) | Outside a set of natural density zero, the proportion for denominator q tends to 1/E at depth ⌊(log₂ q)ᴮ⌋. |
| Theorem 2, two sequences | [`repeating_limit`](Subsum/Repeating.lean) | For either sign and exact denominator 2(2ᴰ ± 1), the proportion tends to 1/E at depth ⌊Dᴮ⌋. |
| Theorem 3, common run | [`common_runs`](Subsum/LongRuns.lean) | Both signs and every shift through 2^⌈D^β⌉ work with the same odd center and any prescribed first r decisions, for all sufficiently large D. |
| Proposition 4 | [`longSurvival`](Subsum/Rows.lean) | Every target 2^(−k) with k ≥ 32 passes through step 2⁶⁰. |

In `aggregate_limit`, `ev = true` restricts the sum to even denominators. Each reduced fraction has the same weight. In `almost_every` the exceptional set may depend on $B$. In `repeating_limit`, `true` gives the plus sign. The denominator is exact in both of these statements because `pool` requires coprimality.

For `common_runs`, fix $0<\beta<\alpha<1$ and take any $r\leq\lfloor D^\alpha\rfloor$. A subset of positions from 1 through $r$ specifies exactly which terms to take. One positive odd center $a<2^{D+2}$ is coprime to both odd parts. For **every** integer $j$ with $|j|\leq 2^{\lceil D^\beta\rceil}$, the two targets

$$
\frac{a+2j}{2(2^D-1)} \qquad \text{and} \qquad \frac{a+2j}{2(2^D+1)}
$$

start with those decisions and pass through step $\lfloor D^B\rfloor$. Taking the largest permitted radius includes every smaller radius in the paper. The coprimality condition applies to the center.

## How to read the proof

1. **Detecting a failure.** [Failure](Subsum/Failure.lean) and [Expansion](Subsum/Expansion.lean) relate the first overshoot to later binary digits by the divisor expansion. These modules and [Basic](Subsum/Basic.lean) adapt the earlier [fixed shifts proof](https://github.com/twinheterodox/lambert-series-and-recurrences/tree/3216d45d4ade0de13c8993eb3018f637e94fd2d8/fixed-mersenne-shifts/lean/FixedShifts). A test may leave some earlier decisions open. [Detector](Subsum/Detector.lean) and [Rare](Subsum/Rare.lean) control the words that are still ambiguous.
2. **Using many tests.** Different tests can ask for the same digit, especially when the digits repeat or alternate with their complements. [Sparse](Subsum/Sparse.lean), [Collision](Subsum/Collision.lean) and [Packing](Subsum/Packing.lean) bound these overlaps and find disjoint sets of positions. [Joint](Subsum/Joint.lean) counts the words for which all the chosen tests are ambiguous. [Periodic](Subsum/Periodic.lean) applies this count to either sign. [Run](Subsum/Run.lean) bounds failures over both signs and all shifts together, leaving a coprime center.
3. **Other denominators.** [Energy](Subsum/Energy.lean) and [Couple](Subsum/Couple.lean) use finite Fourier sums to approximate the required digit positions simultaneously on a rational grid. [Translate](Subsum/Translate.lean) transfers the count to that grid. [Friable](Subsum/Friable.lean) bounds denominators with only small prime factors. [Divisors](Subsum/Divisors.lean) handles large primes that cause frequency collisions. [Typical](Subsum/Typical.lean) combines these estimates for both choices of depth. [Totients](Subsum/Totients.lean) gives the lower bound for the total weight in each aggregate.
4. **The finite certificate.** The [58 rows](../checks/certificate.txt) exclude a first failure on overlapping ranges. [Order](Subsum/Order.lean), [SmallPrimes](Subsum/SmallPrimes.lean) and [Primes](Subsum/Primes.lean) verify primality. [Caps](Subsum/Caps.lean) bounds the divisor contributions. [Cover](Subsum/Cover.lean) joins the ranges, and [Rows](Subsum/Rows.lean) checks the concrete inequalities. The Lean proof does not rely on the output of the [Python checker](../checks/README.md).

## Scope

The first three results prove the limiting proportions in the abstract. The quantitative local estimates, exceptional set rates, arbitrary translates and further denominator families in Theorems 1 and 2 lie outside this selection. The run result omits the bound on the number of ones, stability under changes to bits and the smaller center for an all-skip prescription in Theorem 3. Separate corollaries, perturbations and additional numerical examples are also outside scope. Proposition 4 gives a finite guarantee. It leaves open whether the search for $2^{-32}$ ever fails.

## Checking the proofs

From this directory with Lean 4.36.0, the pinned dependencies, leanexport and Comparator available, run

```sh
lake exe cache get
lake --wfail build SubsumSolution
sh compare.sh
```

The script exports the independent statements and the solution and compares the five declarations in [comparator.json](comparator.json). Only the statement module contains proof placeholders. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. See [formalization.yaml](formalization.yaml) for source attribution, the use of AI and the correspondence to the paper.
