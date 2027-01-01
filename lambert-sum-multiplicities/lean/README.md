# How many copies are needed for a rational Lambert sum?

[Hexagon paper](https://hexagonmath.org/2701.00804v1) · [Manuscript](../output/pdf/lambert-sum-multiplicities.pdf) · [Statements](MultiplicityChallenge.lean) · [Proofs](Multiplicity.lean) · [Comparison targets](comparator.json)

For all sufficiently large bases $b$, the least number of copies that allows a rational infinite sum lies between $b-C$ and $b-1$, with one absolute constant $C$. Lean derives this bound, both rational grids and the common digit rule from [Maynard’s prime distribution estimate](Multiplicity/Distribution.lean). The dominance and exclusion arguments need no external input.

## The five statements

Write $f(n)$ for the number of copies of $w_n=1/(b^n-1)$. We set $f(0)=0$ in a representation. The summand at zero is zero in Lean. Infinite support requires infinitely many positive exponents. Rationality means membership in the image of the rationals in the reals. All five declarations are in the namespace **Multiplicity**.

| Declaration | Scope | Result |
|---|---|---|
| [dominance](Multiplicity.lean#L13) | Proved as stated | The series converges for bounded multiplicities and $b\ge2$. With at most $b-1$ copies the entire tail after $n$ weighs less than $w_n$, so representations are unique. |
| [exclusions](Multiplicity.lean#L25) | Proved as stated | For $b\ge4$ and $m\ge1$, no selection with at most $b-1$ copies, even a finite one, gives $k(b^{m+1}+1)/b^{2m+2}$ for $1\le k<b$. |
| [grid_theorem](Multiplicity.lean#L32) | Conditional reduction | Theorem 1. For all sufficiently large $b$, simultaneously for every $m\ge1$, each positive multiple of $1/b^{2m+1}$ up to $1/b^m$ has a unique infinite representation. With spacing $1/b^{2m+2}$, exactly the $b-1$ points above are absent. |
| [minimum_copies](Multiplicity.lean#L70) | Conditional reduction | The additive bound in Theorem 2. For all sufficiently large $b$, $b-1$ copies suffice. The least feasible limit exists and lies in $[b-C,b-1]$. |
| [digit_rule](Multiplicity.lean#L86) | Conditional reduction | Theorem 8 and the abstract. The sign rule has a unique binary word for each $m$. For every fixed natural $k$ and all sufficiently large $b$, uniformly in $m$, the unique expansion of $1/b^m$ satisfies $f(n)=b u(n)-(Vu)(n)$ for $m<n\le m+b^k$. |

Here $Zu$ sums $u$ over divisors, with $u$ zero through $m$. To obtain $Vu$, take $(Zu)(d+1)$ for $d>m$, put zero elsewhere and apply Möbius inversion. The first bit is one, $(Zu)(n)>0$ for $n>m$, and the bit is one exactly when $(Vu)(n)>0$. The same word works across bases. Applying the statement with $k+1$ gives more positions than $b^k$.

The selection covers the principal contributions in the abstract. It omits the stronger progression and frequency assertions in Theorem 2, the explicit cutoff and all-index signed expansion of Theorem 8, Corollaries 4 and 5, Appendix A, examples and background on the interval with $b$ copies. The binary Erdős problem remains open.

## Prime distribution

[Primes.Maynard](Multiplicity/Distribution.lean) states the form of the Bombieri–Vinogradov estimate in §5.1. For a positive absolute $\gamma$ and any fixed bound, for every sufficiently large integer $X$ we may discard moduli divisible by one prime above the bound. Summed over remaining positive moduli $q\le X^{1/3}$, the maximum error over reduced residue classes in counting primes in $(X,2X)$ is at most $X\exp(-\gamma\sqrt{\log X})$. The expected count is the total number of those primes divided by $\varphi(q)$.

We cite J. Maynard, [Dense clusters of primes in subsets](https://doi.org/10.1112/S0010437X16007296), proof of Theorem 3.2, p. 1526, after (6.15). The citation includes the passage to §5.1. Take a fixed shift, move the endpoints by a bounded amount and decrease $\gamma$ to absorb constants. If no prime is exceptional, choose one above the cutoff. A nonnegative function bounds the errors and vanishes beyond the cutoff. This estimate is an explicit input to three statements. The project does not prove it. The [dyadic prime count](Multiplicity/PNT.lean) follows in Lean from Mathlib.

## Reading the proofs

* [Basic](Multiplicity/Basic.lean) bounds the tail. [Grid](Multiplicity/Grid.lean) rules out the missing values and constructs the remaining expansions by controlling the first possible failure of the greedy choices. [Supply](Multiplicity/Supply.lean) proves the required supply of primes with small weighted divisor tails.
* [Sample](Multiplicity/Sample.lean), [Frequency](Multiplicity/Frequency.lean) and [Pick](Multiplicity/Pick.lean) develop the sieve, the linear and quadratic residue bounds and the simultaneous selection. The proof charges progression errors once, controls short divisors of shifted values and bounds the remaining weighted sum.
* [Table](Multiplicity/Table.lean) sets up one marked successor, enough for the lower bound. [Packing](Multiplicity/Packing.lean) uses the recurrence proved in the earlier large-base project. [Delta](Multiplicity/Delta.lean) and [Places](Multiplicity/Places.lean) combine the four readings at $hp^2,hp,p^2,p$. [Near](Multiplicity/Near.lean) converts the resulting congruence with a bounded positive correction into a nearly maximal digit.
* [Word](Multiplicity/Word.lean) proves rigidity of finite segments and glues them into the common sequence. [Window](Multiplicity/Window.lean) controls carries. [Consequences](Multiplicity/Consequences.lean) treats both short and long initial zero blocks, giving uniformity in $m$.

## Reproducing the checks

Use the pinned Lean and Mathlib 4.36.0 environment. With the Mathlib cache and the Lean export and Comparator tools available, run the following in this directory.

~~~sh
lake --wfail build MultiplicitySolution
lake build MultiplicityChallenge
sh compare.sh
~~~

[MultiplicitySolution](MultiplicitySolution.lean) imports the proofs. The independent challenge imports only Mathlib. Its five statement placeholders let Comparator check the exported solution against the formulas above. There are no proof placeholders in the solution. The [script](compare.sh) regenerates both exports and reads the target list from the configuration. For the declaration audit run the following.

~~~sh
{ echo 'import MultiplicitySolution'
  python3 -c 'import json; print("\n".join("#print axioms "+t for t in json.load(open("comparator.json"))["theorem_names"]))'
} > CheckAxioms.lean
lake env lean CheckAxioms.lean
~~~

The permitted axioms are propositional extensionality, classical choice and quotient soundness. The release checks compare the exported statements and replay the solution with Lean, nanoda and con-ron on a second machine, checking source and export hashes. The [finite computations](../checks/README.md) are separate illustrations.

## Provenance

Prepared by twinheterodox with OpenAI Codex. The [large-base project](https://github.com/twinheterodox/lambert-series-and-recurrences/tree/346c3a510197b4111e43a2cfbbc0268cff312add/erdos-257-large-bases/lean) is included as [LargeBases](LargeBases.lean). It adapts [Prime patterns in rational Lambert sums](https://github.com/twinheterodox/lambert-series-and-recurrences/tree/395dcfc64f7e26293a26501ea4bf1568b9247baa/lambert-sum-complexity/lean) and C. M. Hong’s [Lean certificate](https://doi.org/10.5281/zenodo.25645461). The latter material retains its [CC BY 4.0 license](https://creativecommons.org/licenses/by/4.0/). Original code is under [Apache 2.0](LICENSE). See [NOTICE](NOTICE) and [formalization.yaml](formalization.yaml).
