# Rational relations among sparse Lambert sums

twinheterodox<br>
Prepared with Codex

[Read the paper (PDF)](output/pdf/sparse-lambert-sums.pdf) · [LaTeX source](paper/sparse-lambert-sums.tex)

Two subseries of $\sum_{n\ge1}1/(2^{n^2}-1)$ have irrational difference whenever their selections disagree infinitely often. The same conclusion holds if both selections also include every nonsquare exponent.

For each integer $b\ge2$ and signed integer weights $a_d$ satisfying $\sum_{d\ge1}|a_d|/d<\infty$, Theorem 1 proves that $\sum_{d\ge1} a_d/(b^d-1)$ is rational exactly when the weights vanish eventually. Consequently, a rational linear combination of such sums takes a rational value exactly when its combined weights vanish at every sufficiently large exponent.

Run `make -B` to rebuild the six-page PDF with pdfLaTeX. Run `make check` with Python 3.10 or later to repeat the finite arithmetic checks. The worked examples include exact cancellation at exponent 7 and recovery of the coefficient $a_{3360}=-3$ by rounding in bases 2 and 3.

[Reproduction instructions](README.txt) · [Scope of the independent review](review/scope.txt) · [Sources and earlier results](sources/references.txt)

## License

Project-owned material in this repository, including the corresponding files in earlier public versions and downloads, is available under the [Apache License, Version 2.0](LICENSE). Third-party material retains its own terms. Existing license grants continue to apply.
