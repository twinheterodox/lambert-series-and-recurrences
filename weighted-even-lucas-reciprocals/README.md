# Weighted reciprocal Lucas sums

## Higher weighted Lucas sums and even q-beta values

Write $B_j=\sum_{m\ge1}m^{2j-1}/L_{2m}$. For some $2\le j\le10$, the numbers $1,B_1,B_j$ are linearly independent over $\mathbb Q$. The family contains an infinite linearly independent subfamily. Both conclusions hold with $L_{2am}$ in the denominator for every fixed positive integer $a$.

[Read the paper (PDF)](output/pdf/higher-weight-lucas-sums.pdf) · [LaTeX source](paper/higher-weight-lucas-sums.tex) · [Exact coefficient checker](checks/check_higher_weight_forms.py)

Run `python3 -B checks/check_higher_weight_forms.py` from this paper’s directory to check five cases by exact arithmetic at both quadratic embeddings. [Build instructions](README.txt) · [Expected output](checks/higher-weight-expected.json)

## A weighted reciprocal Lucas sum lies outside ℚ(√5)

For each fixed positive integer $a$, the sum $\sum_{n\ge1} n/L_{2an}$ lies outside $\mathbb Q(\sqrt5)$ and is therefore irrational. The paper proves this from a theorem for the weight-two value $\beta_{1/b}(2)$ at real algebraic integer bases greater than one whose other conjugates have modulus at most one.

[Hexagon 2611.00639v1](https://hexagonmath.org/2611.00639v1) · [Read the paper (PDF)](output/pdf/weighted-even-lucas-reciprocals.pdf) · [LaTeX source](paper/weighted-even-lucas-reciprocals.tex) · [Lean proof](https://github.com/twinheterodox/lambert-series-and-recurrences/blob/f6baa1c6125ae7a29bb9af216c3e97a76a045421/weighted-even-lucas-reciprocals/lean/README.md)

From this paper’s directory, run `python3 -B tools/build_paper.py` to build the paper or `python3 -B checks/check_three_poles.py` to reproduce the exact size-three calculation at both Lucas embeddings. [Requirements and instructions](README.txt) · [Expected output](checks/reference-results.json) · [Review scope](review/audit-scope.json)

The manuscripts and explanatory text are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The software is distributed under [Apache-2.0](LICENSE).
