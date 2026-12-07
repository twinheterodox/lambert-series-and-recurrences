Weighted reciprocals of the even Lucas numbers

Higher weighted Lucas sums and even q-beta values
-------------------------------------------------

For some j between 2 and 10, the sum with numerator m^(2j-1) and
denominator L_(2m) lies outside the rational span of 1 and the sum with
numerator m. The proof also gives infinite rational rank for the weighted
sums at each fixed even Lucas stride.

Read output/pdf/higher-weight-lucas-sums.pdf. From this paper’s directory
run the following commands to reproduce its five pages and exact checks.

    mkdir -p build/higher-weight-lucas-sums
    for pass in 1 2; do
        env TZ=UTC SOURCE_DATE_EPOCH=1795435200 FORCE_SOURCE_DATE=1 \
            pdflatex -no-shell-escape -interaction=batchmode -halt-on-error \
            -file-line-error -output-directory=build/higher-weight-lucas-sums \
            paper/higher-weight-lucas-sums.tex
    done
    python3 -B checks/check_higher_weight_forms.py

The PDF is written to build/higher-weight-lucas-sums/. The build uses
pdfLaTeX with Latin Modern, AMS-LaTeX, mathtools, geometry, microtype,
xcolor and hyperref. Python 3 and SymPy 1.14.0 reproduce the five lines
in checks/higher-weight-expected.json. Each case reconstructs the pole
expansions at both embeddings and checks that clearing the common
denominator gives integers for all the coefficients.

A weighted reciprocal Lucas sum lies outside Q(sqrt(5))
-------------------------------------------------------

For every fixed positive integer a, the sum of n/L_(2an) over n >= 1
lies outside Q(sqrt(5)). At a = 1 it also equals the alternating sum
of the squared reciprocals of the odd-indexed Lucas numbers.

More generally, let b > 1 be a real algebraic integer whose other
conjugates have modulus at most one. The manuscript proves that the
weight-two value beta_(1/b)(2) lies outside Q(b) by estimating an
integer polynomial at every embedding of that field.

Read the paper at output/pdf/weighted-even-lucas-reciprocals.pdf.
The editable source and bibliography are in paper/weighted-even-lucas-reciprocals.tex.

Run both commands from the directory containing this README.

    python3 tools/build_paper.py
    python3 checks/check_three_poles.py

The build requires Python 3, pdfLaTeX with the Latin Modern fonts,
AMS-LaTeX, mathtools, geometry, microtype, needspace, xcolor and hyperref, and
Poppler's pdfinfo. It writes the PDF and paper/build-record.json after
checking the final LaTeX log.

The checker requires Python 3 and SymPy. At determinant size three, it
compares polynomial division with the pole recurrence and checks all
four normalized coefficients, their field conjugates and integrality,
and the sign of the leading coefficient. It uses exact arithmetic.

