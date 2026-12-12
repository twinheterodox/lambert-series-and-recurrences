# Every infinite Lambert subseries with at most three prime factors per exponent is irrational

[Read the paper](output/pdf/lambert-sums-three-prime-factors.pdf) · [LaTeX source](paper/lambert-sums-three-prime-factors.tex) · [Verification archive](output/pdf/lambert-sums-three-prime-factors-checks.zip) · [Review history](review/README.md)

Can we make the irrational sum over all prime exponents at base two rational by adding terms for products of two or three primes? We prove that the answer is **no**. We can even drop prime terms, provided the final selection remains infinite.

## Theorem

Let $b\ge 2$ be an integer and $E$ an infinite set of positive integers. If all but finitely many members of $E$ have at most three prime factors, counted with multiplicity, then

$$
\sum_{n\in E}\frac{1}{b^n-1}
$$

is irrational. The choice is independent for each exponent. For example, we can include $12=2^2\cdot3$ and omit $18=2\cdot3^2$.

It follows that any infinite selection giving a rational sum in [Erdős Problem 257](https://www.erdosproblems.com/257) must include infinitely many exponents with at least four prime factors.

## Why three factors?

Expanding each term as a geometric series gives a coefficient that counts selected divisors. The proof tracks how many of those divisors disappear when we divide by a prime. After three divisions, the last correction asks only whether one particular product belongs to $E$. With a fourth factor allowed, the correction could still depend on how many primes complete that product.

## Reproduce the paper and checks

From this directory, with Python 3.10 or later and pdfLaTeX available, run

```sh
python3 tools/build_paper.py
```

The script compares two clean builds of the paper, creates the ZIP and runs the three programs from a fresh extraction. Both artifacts are written to [output/pdf](output/pdf/). The [verification guide](checks/README.md) lists the individual commands and their scope. The [build record](paper/build-record.json) identifies the tested files.

Project-owned material is available under the [Apache License, Version 2.0](../LICENSE). The verification archive includes the full license.
