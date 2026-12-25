# Linear independence of Lambert sums over power classes

[Paper on Hexagon](https://hexagonmath.org/2612.03097v1) · [Statements](PowerClassesChallenge.lean) · [Proofs](PowerClasses.lean) · [Scope and credits](formalization.yaml)

Lean proves the two explicit relations directly. Assuming the multiplicative large sieve, it proves color independence, the criteria for both signs and sparse changes, the polynomial search and the power saving in the abstract. The power saving uses a longer search than Theorem 3(ii).

## Statements

The base b is an integer at least two and r is a positive integer. Both signs means all distinct powers, using b^j for positive j and (−b)^j for odd j, together with the constant 1. All indices in the counts are positive.

- `color_independence` — Theorem 1 and Corollary 4. For disjoint nonempty unions of r-th power classes, the sums together with 1 are linearly independent over ℚ, including after each set is changed at X^o(1) positions through X.
- `edit_independence` — Corollary 7(i). A nonempty union of r-th power classes with subpower edits gives independent sums at the positive powers of b together with 1. If independence holds for both signs before editing, it persists after editing.
- `sign_criterion` — Corollary 6. A nonempty union of r-th power classes gives dependence for both signs exactly when it has no odd member or its nonzero level polynomials coincide and divide 1 − z^r over ℚ.
- `edited_powers` — Corollary 7(ii). For perfect r-th powers edited on finitely many odd parts, independence for both signs holds exactly when the indicator differs between n and 2^r n for infinitely many n.
- `ray_deletion` — Corollary 7, powers of two. For deletions among the powers of two alone, independence for both signs holds exactly when infinitely many powers of two are deleted and infinitely many retained.
- `polynomial_search` — Theorem 3(i). For any bounded integer sequence a of infinite support with rational Lambert sum at b, and every ε > 0, there exist C, δ > 0 such that for all large Z fewer than ε Z/log Z primes p in [Z, 2Z] have at most Z^δ changes a(p^r n) ≠ a(n) through n ≤ Z^C.
- `long_search` — Final sentence of the abstract. Under the same sequence hypotheses, put c = 1/(10⁷rb). For all large Z fewer than Z^(1−c) primes p in [Z, 2Z] have at most Z^c changes through n ≤ Z^(Z^(5c)).
- `odd_free` — If A contains no odd exponent, the terms at $b$ and $-b$ agree at every selected exponent. For $|b|>1$ both series converge absolutely by comparison with a geometric series, so the equality is an ordinary Lambert series identity. This includes the paper’s integer bases $b\ge 2$. The Lean statement allows any real $b$ and uses totalized division and summation. At $b=1$ division by zero gives zero. At $b=1/2$ the series over all positive even exponents diverges on each side and Lean’s `tsum` assigns zero to both.
- `relation` — For any real b ≥ 2 and positive period r, a common level polynomial P and rational quotient Q with P Q = 1 − z^r give the relation with coefficient polynomial 2(1 − z)Q − 1 at positive bases and coefficient one at −b.

[Findings](PowerClasses/Findings.lean) connects the estimates and applications. A rational relation can be cleared of denominators, so the independence statements test finite integer combinations for rationality. The constant is accounted for by the rational value on the right. Any relation involves just finitely many colors, which can be numbered by natural numbers. The choice r = 2 includes the coloring by squarefree parts. Classes encodes invariance under multiplication by positive r-th powers. Taking the edits to be empty recovers the original sums.

## Analytic input

LargeSieve C with C ≥ 1. For all positive integers N and F, any finite set of distinct primitive Dirichlet characters of conductors at most F and any complex coefficients u, the sum over the characters of the squared absolute values of ∑_{n=1}^N u(n)χ(n) is at most C(N + F²) ∑_{n=1}^N |u(n)|².

The input appears in [Moments](PowerClasses/Moments.lean). Apply R. C. Vaughan’s [The large sieve](https://personal.science.psu.edu/rcv4/LargeSieve.pdf), Theorem 4 on page 8, with starting offset zero. Since q/φ(q) ≥ 1, removing this weight and restricting to a subset of the primitive characters only decreases the left side. Level one is included. The constant C here is independent of the search exponent in Theorem 3(i).

## Proof guide

[Expansion](PowerClasses/Expansion.lean) and [Integer](PowerClasses/Integer.lean) clear denominators and give integral tails of the series of divisor sums. [Abundance](PowerClasses/Abundance.lean) finds many support indices with bounded divisor count. [Assembly](PowerClasses/Assembly.lean) compares readings at two positions obtained by congruences. [CleanSample](PowerClasses/CleanSample.lean) and [Paired](PowerClasses/Paired.lean) control the simultaneous errors. [Search](PowerClasses/Search.lean) turns the resulting contradiction into a bound for the number of exceptional primes.

[PolynomialBound](PowerClasses/PolynomialBound.lean) fixes the depth before choosing a sufficiently small positive δ. [LongBound](PowerClasses/LongBound.lean) instead makes room for all the residual divisors at once. The cutoff applies to n, so the other argument can be as large as p^r times that cutoff. The latter proof retains the exponent and exceptional count of Theorem 3(ii) with the longer cutoff displayed above.

[Rigidity](PowerClasses/Rigidity.lean) uses just the polynomial search. [Colors](PowerClasses/Colors.lean) applies it to integer combinations of indicators. [Span](PowerClasses/Span.lean) establishes the dependence criterion, and [Perfect](PowerClasses/Perfect.lean) and [Deletions](PowerClasses/Deletions.lean) give the two tests after edits.

## Explicit relations

L uses positive exponents. The summand at zero vanishes in Lean. The proof bounds the summands at a positive base by a geometric sequence and reindexes along doubling. On coefficient sequences, D inserts zeros at odd positions and moves each entry from n to 2n. Writing O for the odd part of the indicator of A, the level pattern gives (1 − D^r) 1_A = P(D) O. Multiplication by Q(D) and cancellation by strong induction on positive indices recover O = Q(D) 1_A. For odd exponents the identity 1/(−x − 1) = −1/(x − 1) + 2/(x² − 1) then gives the stated relation between convergent series.

## Scope and credits

The shorter cutoff exp((log Z)^126) in Theorem 3(ii) is outside this proof. The separate exact-period theorem, overlapping families, additional prime divisor applications, numerical checks and other examples are outside the selection.

The proofs adapt support counts and congruences from [Reciprocal mass](https://github.com/twinheterodox/lambert-series-and-recurrences/tree/8b4f784a1eb93c2dd57edaf1a9309e0db9540f5d/reciprocal-mass/lean/ReciprocalMass) and sampling and sieve estimates from [Variation](https://github.com/twinheterodox/lambert-series-and-recurrences/tree/25d47ed5e5d0888c54073a71532dd15c456c47c9/lambert-sum-variation/lean/LambertVariation). Both are by twinheterodox. The adapted proofs compile here.

## Reproduce the checks

From this directory with the pinned Lean 4.36.0 and Mathlib dependencies, run

```sh
lake --wfail build PowerClassesSolution
sh compare.sh
```

The second command requires the Comparator and Lean export tools on the search path. The comparison uses the [target list](comparator.json). Only the separate Challenge uses statement placeholders. The proof was replayed independently with Lean, con-ron and nanoda. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

Prepared with OpenAI Codex. The [metadata](formalization.yaml) distinguishes the paper preparation and audits from the subsequent Lean work.
