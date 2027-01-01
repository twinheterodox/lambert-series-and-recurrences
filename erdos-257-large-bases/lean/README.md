# Erdős Problem 257 in all sufficiently large bases

[Paper on Hexagon](https://hexagonmath.org/2701.00210v1) · [Manuscript](../output/pdf/erdos-257-large-bases.pdf) · [Lean statements](LargeBasesChallenge.lean) · [Proofs](LargeBases.lean) · [Comparison targets](comparator.json)

The Lean proofs establish Theorems 1 and 2, including the two consequences highlighted in the abstract. All constants in the theorem statements are uniform over the bases and selections. The proofs give no useful numerical cutoff. The single-copy question in base two remains open.

## What is proved

Write $f(d)$ for the number of copies of $1/(b^d-1)$. The positive exponents used form an infinite set. We encode this by infinite support of a function on the natural numbers. Adding or deleting index zero leaves infinitude unchanged. At zero the Lean summand has denominator zero and hence value zero. A rational sum means equality to the image of some rational in the reals.

All six declarations are in the namespace **LargeBases**.

| Declaration | Result |
|---|---|
| [convergence](LargeBases.lean#L11) | The series converges for every integer base $b\ge 2$ and uniformly bounded nonnegative integer multiplicities. |
| [bounded_copies](LargeBases.lean#L16) | Theorem 1. One positive integer $B$ works for every $M\ge 1$. If $b>BM$ and every multiplicity is at most $M$, the sum is irrational. |
| [single_copy](LargeBases.lean#L27) | For all sufficiently large bases, the sum over every infinite set of positive exponents is irrational. This uses the sum over the set itself. |
| [linear_copies](LargeBases.lean#L52) | The same conclusion holds with up to $\lfloor\delta b\rfloor$ copies, for an absolute $\delta>0$. The proof takes $\delta=1/(2B)$. |
| [fixed_layer](LargeBases.lean#L71) | Theorem 2, with the full quantitative bound and a fixed pair $(c,h)$ as detailed below. |
| [fixed_prime_count](LargeBases.lean#L88) | One fixed positive $s$ bounded by an absolute constant works for every $\epsilon>0$. For arbitrarily large $x$, more than $x^{1-\epsilon}$ distinct selected exponents in $(x/2,x]$ have exactly $s$ prime factors counted with multiplicity. |

For the last two results assume that the sum is rational and that $f(d)\le b$. There are absolute positive constants $r,A,C,\beta$. One pair of positive integers $c,h$ with $c\le A$ and $\Omega(c)+h\le r$ works for arbitrarily large $x$. At least

$$
x\exp\bigl(-C(\log\log x)^2\bigr)
$$

distinct selected exponents $d$ in $(x/2,x]$ have the form $cw$ with $w$ squarefree and exactly $h$ prime factors, all greater than $x^\beta$. This is the increasing prime product in Theorem 2 since the factors are distinct and can be sorted. The length of the list of prime factors counts multiplicity. Thus $\Omega(d)=\Omega(c)+h$ even without a coprimality condition on $c$ and $w$. The endpoints $x$ in Lean are natural numbers, which suffice for the assertion with real endpoints. The filter on the finite interval counts each $d$ once regardless of its multiplicity or the number of shifts it divides.

## Reading the proof

1. [Series](LargeBases/Series.lean) expresses a rescaled tail in terms of divisor sums. Rationality forces a positive gap from the initial tail and eventual periodicity modulo integers.
2. [Sifting](LargeBases/Sifting.lean), [Tools](LargeBases/Tools.lean), [Sampling](LargeBases/Sampling.lean) and [Mean](LargeBases/Mean.lean) build a common sample on two progressions. They control prime factors, repeated factors and divisor counts, including the infinite remainder beyond the prescribed window.
3. [Divisors](LargeBases/Divisors.lean) counts the contribution left after cancelling the common fixed part. [Peaks](LargeBases/Peaks.lean) uses a least recurring multiplier and a maximal recurring multiplicity to construct two different sizes of change.
4. [CRT](LargeBases/CRT.lean) matches the two progressions except at the prescribed position. [Tails](LargeBases/Tails.lean) bounds the error and obtains the first recurring multiplier. [Comparison](LargeBases/Comparison.lean) forces a further selected divisor. Otherwise the difference of two tails would be an integer strictly between zero and one.
5. [Parameters](LargeBases/Parameters.lean) chooses the uniform bounds. Placing a bounded change at the first position rules out rational sums in large bases. Placing it later bounds the multiplier even when the multiplicity cap equals the base.
6. [Counting](LargeBases/Counting.lean) groups shifts by position, side, cofactor, number of prime factors and dyadic interval. The number of multiples bounds how often an exponent is counted. A finite choice argument fixes the pair across an unbounded sequence of intervals. The final estimate uses the same pair for every positive $\epsilon$.

This is a selection of results. It excludes the additional packing assertion in Proposition 9, Corollary 10 on families of divisors, the limit superior refinements, examples, historical comparisons and the representation and multiplicity bounds in Section 8. The proof uses its own auxiliary constants and counts the witnesses directly. It requires no additional mathematical assumptions or unproved sieve estimates.

## Reproducing the checks

Use the pinned Lean and Mathlib 4.36.0 environment. With the Mathlib cache and the Lean export and Comparator tools available, run the following in this directory.

~~~sh
lake --wfail build LargeBasesSolution
lake build LargeBasesChallenge
sh compare.sh
~~~

[LargeBasesSolution](LargeBasesSolution.lean) imports the proofs. The independent challenge imports only Mathlib. Its six statement placeholders let Comparator check the exported solution against the formulas above. There are no proof placeholders in the solution. The [script](compare.sh) regenerates both exports and reads the target list from the configuration. For the declaration audit run the following.

~~~sh
{ echo 'import LargeBasesSolution'
  python3 -c 'import json; print("\n".join("#print axioms "+t for t in json.load(open("comparator.json"))["theorem_names"]))'
} > CheckAxioms.lean
lake env lean CheckAxioms.lean
~~~

The permitted axioms are propositional extensionality, classical choice and quotient soundness. The release checks compare the exported statements and replay the solution with Lean, nanoda and con-ron on a second machine, checking source and export hashes. The [finite computations](../checks/README.md) are separate illustrations.

## Provenance

Prepared by twinheterodox with OpenAI Codex. The proof adapts material from [Prime patterns in rational Lambert sums](https://github.com/twinheterodox/lambert-series-and-recurrences/tree/395dcfc64f7e26293a26501ea4bf1568b9247baa/lambert-sum-complexity/lean) and C. M. Hong’s [Lean certificate for Erdős Problem 257](https://doi.org/10.5281/zenodo.25645461). The latter material retains its [CC BY 4.0 license](https://creativecommons.org/licenses/by/4.0/). Original code is under [Apache 2.0](LICENSE). See [NOTICE](NOTICE) for changes and attribution and [formalization.yaml](formalization.yaml) for alignment. No separate checkout of the earlier proofs is needed.
