Linear independence of two odd-index Lambert sums
twinheterodox
Prepared with Codex
December 2, 2026

For each integer b ≥ 2, sum over all positive odd integers d and put

    A_b = ∑ 1/(b^d − 1),          B_b = ∑ d²/(b^d − 1).

The numbers 1, A_b and B_b are linearly independent over the rationals.
In particular 1 + 9/7 + 25/31 + 49/127 + ⋯ is irrational. The result
extends the known irrationality of B_b − A_b to B_b − r A_b for every
rational r. Section 5 assembles the proof of the main theorem.

Manuscript

    paper/odd-index-lambert-sums.tex
    output/pdf/odd-index-lambert-sums.pdf

From this directory, run make to build the PDF with two pdfLaTeX passes.
The source uses Latin Modern, AMS-LaTeX, mathtools, microtype, geometry,
xcolor and hyperref. Bibliographic references are in the TeX file.

Exact checks

    python3 checks/check_mixed.py
    python3 checks/check_symbolic.py
    python3 checks/independent_checks.py

The first program uses only the Python standard library (3.9 or later).
It verifies the series identities, numerator and denominator divisibility
for 111 determinant polynomials, and finite-difference identities at
primitive roots in the field with 241 elements.

The second program independently computes 25 entire determinants over the
rational function field in the base and tests 100 specializations.

The third program uses a different polynomial basis to reproduce the
integer-base and symbolic calculations. It includes three further signed
examples at base 12, for 716 coefficient tests in all. It also verifies
the two polynomial identities in the telescoping evaluation of the
denominator constant and encloses the same integral by rational bounds.

The second and third programs use python-flint. To reproduce all three
recorded outputs in an isolated environment, run these commands here.

    python3 -m venv .venv
    .venv/bin/python -m pip install -r checks/requirements.txt
    make check PYTHON=.venv/bin/python

The reference outputs are checks/expected-mixed.txt,
checks/expected-symbolic.txt and checks/expected-independent.txt.
See the Verification section of the paper and review/scope.txt for the
scope of the proof review and finite checks.
