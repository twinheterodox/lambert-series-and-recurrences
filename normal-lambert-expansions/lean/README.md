# Normal Lambert expansions and sparse recovery

For ordinary binary weights, a rational total rules out a normal record. For Lambert weights, even the total 1/2 has continuum many normal records. A single sparse set of observations distinguishes any two records of the same total.

This Lean project proves six results from the [paper](https://hexagonmath.org/2701.00912v1). They cover the principal claims of the abstract without additional mathematical assumptions. The [independent statements](NormalLambertChallenge.lean) and [Comparator configuration](comparator.json) specify the exact claims.

## Reading the statements

Let $b,k\ge 2$ be integers, $q=bk$ and $\alpha=\log k/\log q$. A record $a$ has digits in $\{0,\ldots,q-1\}$ starting at position 1. Lean fixes the unused coordinate $a_0$ to zero. Its Lambert total and its ordinary base-$q$ code are

$$
L_b(a)=\sum_{n\ge 1}\frac{a_n}{b^n-1},\qquad C_q(a)=\sum_{n\ge 1}\frac{a_n}{q^n}.
$$

The Lambert series in Lean includes a zero term at index zero because division by zero returns zero. The fiber at $x$ is the set of codes $C_q(a)$ with $L_b(a)=x$. Normality means every word of every length $s\ge 1$ has limiting frequency $q^{-s}$, counting overlapping occurrences.

| Lean declaration in NormalLambert | What it establishes |
| --- | --- |
| [dimension](NormalLambert/Positive.lean#L95) | For each total strictly between zero and $(q-1)\sum_{n\ge 1}1/(b^n-1)$ the fiber has positive finite Hausdorff measure in dimension $\alpha$ and has Hausdorff dimension $\alpha$ (Theorem 1). |
| [normality](NormalLambert/Normality.lean#L72) | For every total, the codes with even one nonnormal representative in the fiber have zero $\alpha$-dimensional Hausdorff measure (Theorem 1). |
| [half](NormalLambert/Continuum.lean#L64) | With $b=2$ and $q=4$ there is an injection from all binary sequences into normal records of total $1/2$. All four-symbol records can in turn be encoded by pairs of bits. |
| [ordinary](NormalLambert/Ordinary.lean#L84) | For arbitrary integers $b,q\ge 2$, a normal record on $q$ symbols gives irrational $C_b(a)$. This proves the contrast in the abstract, related to Proposition 12(i). |
| [recovery](NormalLambert.lean#L11) | With $b=2$ and $q=4$ one sparse set works for every total. Equality of totals and equality of the observed digits imply equality of the records. This is the exact recovery consequence of Theorem 2. |
| [deletion](NormalLambert/Delete.lean#L133) | One set works both for recovery and for Corollary 3. In every integer base $b\ge 2$, deleting the set from any bounded signed integer sequence with infinitely many nonzero entries outside it gives a convergent transcendental Lambert sum. |

In the last two rows we can prescribe **any** real function $h(X)$ tending to infinity. The set is infinite, consists of positive indices, contains 2 and has at most $h(X)$ elements up to $X$ for all sufficiently large $X$. No monotonicity is needed.

## How the proofs work

* The [upper bound](NormalLambert/Upper.lean) counts possible prefixes after splitting a digit into a forced digit and a multiple of $b$. For the lower bound, the [cost estimates](NormalLambert/Costs.lean) show that the gaps excluded during reconstruction leave positive measure in the free digits. The argument also controls the free digits arising from sets of zero Hausdorff measure.
* The normality proof uses real indicator functions. [Prime factors](NormalLambert/Bands.lean) provide many ways to vary an earlier free digit. [Moment estimates](NormalLambert/Moment.lean) control fluctuations. The [frequency argument](NormalLambert/Frequency.lean) obtains the limiting joint block frequencies. The proof of abundance then constructs distinct normal records from a perfect subset of the surviving free codes.
* The [recovery argument](NormalLambert/Recover.lean) uses pairs of progressions to detect a first disagreement. The [deletion argument](NormalLambert/Delete.lean) handles the remaining countable family of records with algebraic totals.

The six statements leave out the sharp prefix counts, the positive lower density of disagreements, error tolerance, list sizes, further signed and protected variants, the full countable family theorem, the geometric classification, irrational roots and numerical examples.

## Reproducing the checks

Use the pinned Lean and Mathlib 4.36.0 environment. With the Mathlib cache and the Lean export and Comparator tools available, run the following in this directory.

~~~sh
lake --wfail build NormalLambertSolution
lake build NormalLambertChallenge
sh compare.sh
~~~

[NormalLambertSolution](NormalLambertSolution.lean) imports the proofs. The independent challenge imports only Mathlib. Its six statement placeholders let Comparator check the exported solution against the formulas above. There are no proof placeholders in the solution. The [script](compare.sh) regenerates both exports and reads the target list from the configuration. For the declaration audit run the following.

~~~sh
{ echo 'import NormalLambertSolution'
  python3 -c 'import json; print("\n".join("#print axioms "+t for t in json.load(open("comparator.json"))["theorem_names"]))'
} > CheckAxioms.lean
lake env lean CheckAxioms.lean
~~~

The permitted axioms are propositional extensionality, classical choice and quotient soundness. The release checks compare the exported statements and replay the solution with Lean, nanoda and con-ron on a second machine, checking source and export hashes. The [finite computations](../checks/README.md) are separate illustrations.

## Provenance

Prepared by twinheterodox with OpenAI Codex. The [large-base project](https://github.com/twinheterodox/lambert-series-and-recurrences/tree/346c3a510197b4111e43a2cfbbc0268cff312add/erdos-257-large-bases/lean) is included as [LargeBases](LargeBases.lean). It adapts [Prime patterns in rational Lambert sums](https://github.com/twinheterodox/lambert-series-and-recurrences/tree/395dcfc64f7e26293a26501ea4bf1568b9247baa/lambert-sum-complexity/lean) and C. M. Hong’s [Lean certificate](https://doi.org/10.5281/zenodo.25645461). The latter material retains its [CC BY 4.0 license](https://creativecommons.org/licenses/by/4.0/). Original code is under [Apache 2.0](LICENSE). See [NOTICE](NOTICE) and [formalization.yaml](formalization.yaml).
