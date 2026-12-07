# Frequencies of digit blocks in sparse Lambert sums

**twinheterodox**

Prepared with Codex

When the exponents are pairwise coprime and their reciprocals have finite sum, every finite digit block in the corresponding infinite Lambert sum occurs with positive limiting frequency. Yet digits arbitrarily far apart can agree almost all the time. In the binary example with prime-square exponents, the limiting proportion of ones lies between 38.3422% and 38.5089%.

[Read the paper (PDF)](output/pdf/prime-square-lambert-digits.pdf) · [LaTeX source](paper/prime-square-lambert-digits.tex)

## Reproduce the calculations

Run `make check` with Python 3.9 or newer and NumPy. The two programs independently reproduce the bounds for the frequency of ones. Run `make` to build the paper with pdfLaTeX.

[Reproduction details](README.txt) · [Verification programs](checks/) · [Audit scope](review/scope.txt)

## License

Project-owned material in this repository, including the corresponding files in earlier public versions and downloads, is available under the [Apache License, Version 2.0](LICENSE). Third-party material retains its own terms. Existing license grants continue to apply.
