# A signed sum of reciprocal Fibonacci squares

twinheterodox
Prepared with Codex
December 6, 2026

Read the manuscript in [`output/pdf/signed-fibonacci-squares.pdf`](output/pdf/signed-fibonacci-squares.pdf).
Its editable source is [`paper/signed-fibonacci-squares.tex`](paper/signed-fibonacci-squares.tex).

The reciprocal squares of F_2, F_4, F_6, ... taken with the repeating
weights +1, -1, 0 give a number outside Q(sqrt(5)). Theorem 1 states
the Fibonacci result. Section 1 proves it from the general theorem.
Sections 2–4 prove that theorem for every algebraic integer b > 1
whose other conjugates have modulus at most one. Section 5 gives a
second proof for the Fibonacci base and other reciprocal quadratic units.
Corollary 3 gives the corresponding field exclusion for every integer
recurrence trace T >= 3 and for every stride of even Fibonacci indices.

## Reproduction

Run these commands in the directory containing this README.

```sh
make
make check
```

The PDF build uses GNU Make and pdfLaTeX with Latin Modern, microtype,
amsmath, amssymb, amsthm, geometry, xcolor and hyperref. The exact checks
require Python 3 and SymPy. The [`Makefile`](Makefile) sets the build timestamp and
runs LaTeX twice. Intermediate files are written to .build/.

The three scripts can also be run individually.

```sh
python3 -B checks/check_fibonacci.py
python3 -B checks/check_margin.py
python3 -B checks/check_entry.py
```

The first checks the printed two-row formula, symbolic integrality in
three small sizes and 25 integer specializations at each conjugate
Fibonacci base. It encloses the signed sum with rational arithmetic,
checks 31 Fibonacci terms and compares 264 terms of the recurrence
specializations. The second uses fractions for the piecewise integrals
from Krisman's denominator estimate and certifies a positive margin
greater than 1/20. The third tests the entry identity in the direct
quadratic proof by comparing both sides on a basis of finite moments.
The expected output is in [`checks/expected.txt`](checks/expected.txt).

The named external inputs, versions and section numbers are in the
manuscript. The proof for unbounded determinant size uses those results
and the arguments in Sections 3–5. The finite checks can be replayed
independently of the PDF build.

## License

Project-owned material in this repository, including the corresponding files
in earlier public versions and downloads, is available under the Apache
License, Version 2.0. The full text is in [`LICENSE`](LICENSE). Third-party material
retains its own terms. Existing license grants continue to apply.
