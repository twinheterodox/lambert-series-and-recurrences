# Sources and reading guide

The [manuscript](../output/pdf/mersenne-greedy-survival.pdf) contains the full bibliography. The following passages explain how the arguments fit together.

## Background on the subsum set

- [Erdős, 1968, p. 222, (2)](https://www.renyi.hu/~p_erdos/1969-09.pdf) allowed the integer base to vary. [Erdős and Graham, p. 62, (iii)](https://mathweb.ucsd.edu/~ronspubs/80_11_number_theory.pdf#page=58) discuss base two specifically. See also [Erdős, 1988, p. 105](https://doi.org/10.1017/CBO9780511897184.009), [Erdős Problem 257](https://www.erdosproblems.com/257) and [Kovač and Tao, §2 and Remark 4.1](https://arxiv.org/abs/2406.17593v4).
- [Kakeya, p. 251](https://doi.org/10.11429/ptmps1907.7.14_250) and [Nitecki, Theorem 4](https://arxiv.org/abs/1106.3779v2) give the classical setting. The attribution to [Hornich](https://doi.org/10.1007/BF01707309) follows Nitecki. The paper derives the measure directly.
- [Cook, Theorem 1.8](https://wcook04.github.io/practical-formal-verification/papers/erdos257-mersenne-reasoning-surface.pdf) and [Ringer, Remark 9.11](https://hexagonmath.org/2612.01141v1) discuss the reciprocal Mersenne set. Ringer gives the limiting proportion when the denominator bound tends to infinity before the depth.

## What changes when the depth grows?

- [Erdős, 1948, pp. 63–64](https://www.renyi.hu/~p_erdos/1948-04.pdf) uses the divisor expansion behind the repeated binary contributions. The identity is displayed in [Erdős, 1968, p. 222, (1)](https://www.renyi.hu/~p_erdos/1969-09.pdf). [Rational subsums with fixed sparse Mersenne shifts, §2 and Theorem 2](https://hexagonmath.org/2612.02532v1) uses a later observation to test a possible first failure and treats halvings of each fixed positive rational.
- [Hong on rational survivors, Theorem 1, Lemmas 3–6 and Theorem 8](https://hexagonmath.org/2612.04767v1) supplies the comparison with exponent $5/2$, the method of tracing earlier decisions, the Fourier comparison and the perturbation argument. Here a test can leave earlier decisions undecided. Averaging the number of distinct positions it needs lets us choose many tests using disjoint sets of digits.
- [Hong on exact denominators, Theorem 1](https://hexagonmath.org/2612.04979v1) has uniformity over the entire odd part of a denominator with a large power of two. Our exact-denominator statements have different hypotheses. [Hong on infinite survival, Theorem 7 and Corollary 16](https://hexagonmath.org/2612.04466v1) assumes a uniform prime-pattern hypothesis. The finite results here use no such hypothesis.

## The certificate

[Hong on the target one half, Lemma 1 and Theorem 5](https://hexagonmath.org/2612.04766v1) provides the observation used in Section 2. His computation concerns $1/2$. The certificate here concerns $2^{-k}$ for $k\ge32$ and specified periodic targets.

[Pratt](https://doi.org/10.1137/0204018) introduced short primality certificates. We used the description in [Wimmer and Noschinski, pp. 1–2](https://isa-afp.org/browser_info/current/AFP/Pratt_Certificate/document.pdf) and give the elementary order argument in Section 2. The [verifier](../checks/check.py) is a standalone Python program.
