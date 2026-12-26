# Sources for the common-shift problem

The [paper](../output/pdf/typical-mersenne-shifts.pdf) includes the bibliography and proofs. The references below identify the closest comparisons and the sources for the methods. The literature search was targeted.

## Earlier Mersenne questions

- [Erdős, 1968, p. 222, equation (2)](https://www.renyi.hu/~p_erdos/1969-09.pdf) discusses varying the integer base. He considered a rational sum plausible. [Erdős and Graham, p. 62, (iii)](https://mathweb.ucsd.edu/~ronspubs/80_11_number_theory.pdf#page=58) discuss base two. See [Problem 257](https://www.erdosproblems.com/257).
- [Kovač and Tao, Remark 4.1](https://arxiv.org/abs/2406.17593v4) show strict separation for the unshifted problem, using their parameter for the base. [Cook, Theorem 1.8 and Remark 1.10](https://wcook04.github.io/practical-formal-verification/papers/erdos257-mersenne-reasoning-surface.pdf) gives the measure and geometry of the base-two set.
- [Rational subsums with fixed sparse Mersenne shifts, Theorem 1](https://hexagonmath.org/2612.02532v1) constructs a single list that takes the values 1 and 2 for the shifts at different indices. The present paper uses just one real shift, repeated at every index.

## Cantor sets and moving parameters

- [Kakeya, p. 251](https://doi.org/10.11429/ptmps1907.7.14_250) gives an interval criterion in terms of tails. [Nitecki, Theorem 4](https://arxiv.org/abs/1106.3779v2) explains the strict-separation case and attributes the result to [Hornich](https://doi.org/10.1007/BF01707309). We follow Nitecki for this attribution. The full text of Hornich was unavailable. Section 2 derives the interval count, gaps and their motion directly.
- [Jiang, Kong and Li, Corollary 1.3 and Remark 1.4](https://arxiv.org/abs/2102.13264v2) study membership of a fixed point as the contraction ratio varies. Almost all parameters in their family exclude every positive rational. Here the binary scale is fixed while the sizes and positions of the gaps change.

## Measuring exceptional sets

- [Beresnevich and Velani, Theorem 2](https://arxiv.org/abs/math/0412141v3) transfers a full-measure assertion for enlarged balls to Hausdorff measure for smaller balls.
- [Durand, Theorems 1 and 2](https://arxiv.org/abs/0803.3852v1) and [his survey, Theorems 6.9 and 6.10](https://doi.org/10.5802/ambp.349) describe stability under countable intersection and changes of variable and its relation to ubiquity.
- [He, Definition 2.3 and Theorems 2.4 and 2.5](https://arxiv.org/abs/2402.00513v3) treats full measure for the given gauge together with countable intersection. Section 7 of the manuscript proves directly the interval estimate needed here, including for charges that require keeping several levels per stage.

The principal arithmetic steps are the rescaling in Section 3, counting a fixed grid point over all halvings in Section 5.3, and using the poles of each infinite sum to handle tangencies in Section 6.1. The cited metric theory supplies context for Section 7. Its theorems are not required as assumptions.

