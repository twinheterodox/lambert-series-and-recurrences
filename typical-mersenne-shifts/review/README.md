# Review guide

An independent AI audit on 26 December 2026 checked the mathematics and exposition of the eleven-page draft and found no gaps in Theorems 1–3, Lemmas 4–5 or Corollary 6. The auditor independently reproduced all 648 gap tests, 756 endpoint calculations and both leading constants. This was a mathematical review without formal verification.

The [revised manuscript](../output/pdf/typical-mersenne-shifts.pdf) incorporates the review's observation about the interval near $3/2$ and develops the conditional distribution in Section 3.3. This section was added after the audit. To check the joint limit, compare the expected number of failures with the probability of at least one. Their difference bounds the cost of keeping only the first failure. The [build record](../paper/build-record.json) identifies the revised files.

## Suggested order

1. **Theorem 1 and Section 2.** Check the order of the quantifiers. One shift is fixed, and the threshold may depend on the target. The binary expansions at a dyadic point label two endpoints. Their position depends on the first one, while the width depends on the last one of the terminating expansion. Uniform comparisons for general $b$ are on compact subintervals of $(0,b)$.
2. **Theorem 2.** The scaled parameter tends to zero. This part therefore needs its own uniform estimates. For each $m$, discard the countable set of finite representations. Verify the change of variable, the missing squares and cubes estimate and the two endpoint expansions. In the union over later halvings take finite cutoffs before passing to the limit. The second term of the centre expansion separates repetitions of the same label. The majorant for all later levels is summable.
3. **Theorem 3, upper bound.** Check that the analytic graphs cover every positive algebraic target, including at parameters algebraic over the ground field. For each graph, the finite coincidences classed as identities can account for at most one halving. The stationary case needs the lower bound in (9) and counts the same grid points over all halvings together.
4. **Lemma 4.** The meromorphic identity argument uses only infinite selections. A cylinder includes finite truncations, and the next derivative has a uniform sign throughout the cylinder and interval. Check that a witness can be truncated, brought to a zero and then moved past that zero without another string reaching zero.
5. **Lemma 5.** Check the thinning by size of the charge, the separation of children at different levels, the rounding loss at the edges of triples and the two terms in the short-interval bound. The constant in the bound is independent of the mass parameter. Its range of validity can depend on that parameter. The proof also treats gauges on the logarithmic borderline.
6. **Corollary 6.** Changing the shift need not preserve its rational function field. It does preserve the real algebraic closure under the stated hypotheses. Countably many local inverses suffice. The conclusion includes all transcendental generators in that field in the allowed interval. It does not include the algebraic shift 1.

## Scope of the checks

The [program](../checks/check.py) checks interval endpoints, series identities and selected separation estimates by integer and rational arithmetic. See the [verification notes](../checks/README.md) for the precise ranges. The data do not establish the almost-everywhere statements, the Hausdorff measure test or any conclusion about a specific rational shift.

The [reading guide](../sources/README.md) separates the classical geometry and metric methods from the moving-parameter arguments.

