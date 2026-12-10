# Independent Lambert sums over prescribed prime classes

twinheterodox
Prepared with Codex

Choose any infinite set of primes and fix an integer b >= 2. For j >= 1,
sum 1/(b^m - 1) over products of j distinct primes from the chosen set,
counting each product once. These sums, together with 1, are linearly
independent over the rationals.

For finitely many disjoint prime sets the theorem separates the number
of factors from each set if every set has reciprocal-prime sum at least
delta log log log x up to x, eventually, for some delta > 0. For example,
it distinguishes all three ways of pairing the two odd prime classes
modulo four. In particular the sum with pq = 3 (mod 4) is irrational.
Section 2 also gives independence with 1 for disjoint infinite prime
sets whose reciprocal sums are all finite.

- [Read](output/pdf/prime-products-by-class.pdf)
- [Source](paper/prime-products-by-class.tex)
- [Dependencies](sources/references.txt)
- [Review](review/scope.txt)

From this directory, run make to build the PDF with pdfLaTeX or make
check to run all three finite verification programs with standard-library
Python 3.8 or later. The mathematical proof of the asymptotic estimates
is in Sections 3–5. The first program also compares its entire output
with [`checks/mixed-classes-results.json`](checks/mixed-classes-results.json).

The parent repository's Apache License, Version 2.0, covers the
project-owned source, manuscript and verification files.
