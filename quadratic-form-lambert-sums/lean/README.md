# Rational relations among Lambert sums over quadratic forms

[Paper on Hexagon](https://hexagonmath.org/2612.03556v1) · [Statements](FormPrimesChallenge.lean) · [Proofs](FormPrimes.lean) · [Scope and credits](formalization.yaml)

Lean proves the prime multiplier lemma. Under explicit literature hypotheses it establishes exact cancellation, eventual cancellation after sparse edits, positive prime density for every pattern and independence with 1 across all positive powers for both the pattern and squarefree families.

## Results

- `prime_invariance` — Lemma 3 is the positive-value case of this result. Lean allows any integer n and an integer prime p of either sign. A negative p reverses the sign of n when n is nonzero. For Q(x,y) = ax² + cxy + dy² and Δ = c² − 4ad, let p = u² − Δv² be an integer prime that does not divide 2Δ. Then Q represents n if and only if it represents pn. The equivalence includes primitive representations and, when u ≡ 1 and v ≡ 0 modulo m, any prescribed pair of residue classes.
- `cancellation` — Theorem 1. At any integer base b ≥ 2 a finite rational combination of selection sums at positive powers of b is rational exactly when the weights cancel at every positive exponent over b. The value must then be zero.
- `edited` — Theorem 1 with edits. Allow independent changes at Xᵒ⁽¹⁾ exponents through X in each selection. Rationality is equivalent to vanishing of the edited weights at all sufficiently large exponents.
- `squarefree_independence` — Theorem 7, squarefree family. The sums over values of x² + ky² for all positive squarefree integers k and all positive powers of b are linearly independent over the rationals together with 1, even after independent subpower changes.
- `pattern_density` — Theorem 8. For every finite set Q of odd primes and each subset T the primes represented by x² + qy² exactly for q in T among Q have a positive limiting proportion among primes.
- `pattern_independence` — Theorem 8. The sums for all these patterns at all positive powers of b are linearly independent over the rationals together with 1, even after independent subpower changes.

The cancellation results and the squarefree result use inputs 1–4 below. Pattern density uses 5–7. Pattern independence uses all seven. Each is a hypothesis in the corresponding statement. The multiplier lemma needs none of them.

## How the proof works

[Selections](FormPrimes/Selections.lean) allows every rule determined by finitely many tests and a residue of the exponent. The third entry in a test is the modulus minus one. Primitivity and coordinate congruences can be imposed together. [Basic](FormPrimes/Basic.lean) proves the multiplier lemma.

The maps are uI ± vT, where T sends (x,y) to (−cx − 2dy, 2ax + cy). Their product is pI. On a primitive input at least one image remains nonzero modulo p, since the two images add to 2u times the input and p does not divide 2u. Any common divisor of the chosen image divides p.

For the reverse direction, multiply each coordinate of one image by each coordinate of the other. Each of the four products is an integral linear combination of p and Q(x,y). If p divides Q(x,y), one entire image is divisible by p. Divide it by p. The opposite map takes the quotient back to the original pair, proving the residue and primitivity assertions without division modulo m.

[Axis](FormPrimes/Axis.lean) and [SquareStep](FormPrimes/SquareStep.lean) handle zero discriminant by leaving one coordinate free to secure primitivity. [Splitting](FormPrimes/Splitting.lean) converts a ray generator into integral coefficients. The trace and norm imply that 2dy is integral, so choosing M divisible by 2dm gives the requested congruences modulo m. The square discriminant case is explicit. Each selection is unchanged by multiplying the index by p² for a common set of primes.

[Combos](FormPrimes/Combos.lean) regroups the series over the common base. The weight at n adds cᵢ for exactly those i with jᵢ dividing n and n/jᵢ selected. [Repeat](FormPrimes/Repeat.lean) and [Cancellation](FormPrimes/Cancellation.lean) use the polynomial prime search to rule out persistent nonzero weights. An edit count bounded by a constant times X^η for every η > 0 satisfies the formal bound X^α eventually for every α > 0 by taking η = α/2.

[Isolate](FormPrimes/Isolate.lean) takes the least power index with any nonzero coefficient. A value coprime to all power indices and belonging to just one of the competing sets singles out that coefficient. A rational value of a combination encodes a possible relation with 1.

- [Inertia](FormPrimes/Inertia.lean) constructs a group element with any prescribed pattern by multiplying inertia elements for the missing answers. The set of all elements with that pattern is conjugation-invariant. [Patterns](FormPrimes/Patterns.lean) proves the positive limit and obtains arbitrarily large isolating primes.
- [Separate](FormPrimes/Separate.lean) distinguishes two squarefree parameters via a prime factor dividing exactly one of them. It prescribes the signs using the Chinese remainder theorem, quadratic reciprocity and Dirichlet’s theorem in Mathlib. [LiftRoot](FormPrimes/LiftRoot.lean) arranges divisibility exactly once. [Squarefree](FormPrimes/Squarefree.lean) combines the congruences to avoid every competing form.

## External inputs

1. `LargeSieve` C with C ≥ 1. For every N,F ≥ 1 and complex sequence, the sum of squared character sums on [1,N] over any subset of primitive characters of levels up to F is at most C(N + F²) times the sum of squared absolute values on [1,N]. [R. C. Vaughan, Theorem 4, p. 8, with offset zero](https://personal.science.psu.edu/rcv4/LargeSieve.pdf)
2. `ChebSplit` F. The filter F tends to infinity and contains the primes. For each predicate in F there is ρ > 0 such that for arbitrarily large real Z at least ρZ/log Z primes in [Z,2Z] satisfy it. [J. Thorner, A. Zaman, arXiv 1604.01750v2, p. 2, prime-counting form](https://arxiv.org/pdf/1604.01750v2)
3. `Cyclotomic` F. For each nonzero integer m, eventually along F one has p ≡ 1 modulo m. [A. V. Sutherland, MIT 18.785 (2019), Lecture 21, Proposition 21.1, §21.2 and Definition 21.3](https://math.mit.edu/classes/18.785/2019fa/LectureNotes21.pdf)
4. `NarrowRay` F. For each nonsquare integer d and nonzero integer M, eventually along F there exist rational x,y with 2x and x² − dy² integral and (1 + Mx)² − d(My)² = p. [A. V. Sutherland, MIT 18.785 (2019), Lecture 21, Proposition 21.1, §21.2 and Definition 21.3](https://math.mit.edu/classes/18.785/2019fa/LectureNotes21.pdf) [A. V. Sutherland, MIT 18.785 (2019), Lecture 22, §22.5](https://math.mit.edu/classes/18.785/2019fa/LectureNotes22.pdf)
5. `ChebClasses` fr. For every conjugation-invariant subset D of the finite group G, the proportion of primes p ≤ N with fr(p) in D tends to |D|/|G|. [J. Thorner, A. Zaman, arXiv 1604.01750v2, p. 2, prime-counting form](https://arxiv.org/pdf/1604.01750v2)
6. `Cox` Q U fr. For each q in Q, all sufficiently large primes p are represented by x² + qy² exactly when fr(p) belongs to U(q). [D. A. Cox, Wiley (1989), Theorem 9.4, p. 181](https://www.math.utoronto.ca/~ila/Cox-Primes_of_the_form_x2%2Bny2.pdf) [A. V. Sutherland, MIT 18.785 (2019), Lecture 21, Proposition 21.1, §21.2 and Definition 21.3](https://math.mit.edu/classes/18.785/2019fa/LectureNotes21.pdf)
7. `Ramification` Q U I. For each q in Q the subgroup U(q) is normal and does not contain I(q). It contains I(l) for every prime l not dividing 4q. [J. Voight, corrected version, Proposition 2.1, p. 3](https://jvoight.github.io/articles/quadforms-mcom-fixed-errata-071918.pdf) [A. V. Sutherland, MIT 18.785 (2019), Lecture 7, Propositions 7.12, 7.13 and 7.20](https://math.mit.edu/classes/18.785/2019fa/LectureNotes7.pdf)

For input 1 use Vaughan with offset zero. Dropping the weights q/φ(q) ≥ 1 and restricting to a subset of primitive characters can only decrease the left side.

For inputs 2–4 take the filter generated by primes splitting completely in each finite Galois extension of the rationals, allowing finitely many exceptions. Finite intersections contain the splitting primes of a compositum outside a finite set. Chebotarev for the identity, applied at 2Z and Z, gives input 2. Frobenius acts on roots of unity by the p-th power, giving input 3. For input 4 include the normal closure of the narrow ray class field of ℚ(√d) for modulus M with every real place. A degree-one prime above p has trivial ray class, hence an integral generator congruent to 1 modulo M and positive at the real places. Its norm is p. Write the generator as 1 + M(x + y√d). The quotient x + y√d is integral, so its trace and norm are integers. Lean carries out the remaining passage to the required order and congruences.

For inputs 5–7 take the Galois group of the compositum of the ring class fields of discriminants −4q. Choose Frobenius representatives at unramified primes and any values at the finitely many exceptions. The prime-counting theorem summed over classes gives input 5. The kernel U(q) of restriction to each ring class field is normal. Cox identifies representation with complete splitting outside the exceptional primes. Inertia I(l) at a chosen prime above l maps onto inertia in each subfield that is Galois over the rationals. The quadratic subfield ℚ(√−q) ramifies at q. Its discriminant divides 4q and the conductor of the order divides 2, so the ring class field is unramified away from 2q. This gives input 7.

## Scope and credits

The classification for two forms, the general distinct-field theorem beyond the squarefree family, and the remaining corollaries and examples are outside this selection.

[Power](FormPrimes/Power) adapts the polynomial search and its dependencies from twinheterodox’s [Linear independence of Lambert sums over power classes](https://github.com/twinheterodox/lambert-series-and-recurrences/tree/c3cce3de7ada839b8d48dcb43e2a7a24dfda5ab0/lambert-sums-over-power-classes/lean/PowerClasses). These modules build here from source.

## Reproduce the checks

From this directory with the pinned Lean 4.36.0 and Mathlib dependencies, run

```sh
lake --wfail build FormPrimesSolution
sh compare.sh
```

The second command requires the Comparator and Lean export tools on the search path. The comparison uses the [target list](comparator.json). Only the separate Challenge uses statement placeholders. The proof was replayed independently with Lean, con-ron and nanoda. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

Prepared with OpenAI Codex. The [metadata](formalization.yaml) distinguishes the paper preparation and audits from the subsequent Lean work.
