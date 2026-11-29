Rational relations among sparse Lambert sums
twinheterodox
Prepared with Codex
November 29, 2026

The reader PDF is output/pdf/sparse-lambert-sums.pdf.
The editable manuscript is paper/sparse-lambert-sums.tex.

For each integer b >= 2 and integer sequence a with sum |a_d|/d finite,
the series sum a_d/(b^d-1) is rational exactly when a has finite support.
In particular, if two Lambert subseries disagree at infinitely many
exponents and the reciprocals of those exponents have finite sum, their
values differ by an irrational number. The common exponents are arbitrary.
The paper also treats denominators b^d+1 and (-b)^d-1.

From this directory, build the PDF with GNU Make and pdfLaTeX.

    make

The document uses Latin Modern, microtype, AMS-LaTeX, booktabs, geometry,
xcolor and hyperref. Build intermediates go in .build/.

Run the two exact arithmetic checkers with Python 3.10 or later.
Both use only the standard library.

    make check

checks/check_corners.py verifies all three rows of the four-point example
at d=35, complete progression means, and cancellations at exponents not
divisible by the chosen d. For six signed multiples of d=3360 it also
checks the error bound and recovers the coefficient -3 by rounding in
bases 2 and 3.
checks/independent_checks.py reproduces the independent audit's arithmetic,
including 12,960 progression means, 4,210 mixed-difference cancellations,
and both denominator transformations in four bases.

sources/references.txt identifies the primary sources and how they enter
the argument. review/scope.txt identifies the editions covered by the
mathematical and exposition reviews. paper/build-record.json records the
typeset edition and build checks.
