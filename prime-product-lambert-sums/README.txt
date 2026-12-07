Lambert sums over products of distinct primes
twinheterodox
Prepared with Codex

For each integer base b >= 2, let S_j(b) be the sum of 1/(b^m-1) over
squarefree m with exactly j prime factors. The paper proves that
1, S_1(b), S_2(b), ... are linearly independent over the rationals.
In particular the sum over all products pq of two distinct primes is
irrational. Section 1 compares this with the adjacent-prime case of the
sparse Lambert theorem and the earlier theorem for finite multipliers.

Manuscript     paper/prime-product-lambert-sums.tex
Reader PDF     output/pdf/prime-product-lambert-sums.pdf
Exact checks   checks/check_prime_products.py and checks/independent_checks.py
References     sources/references.txt
Review scope   review/scope.txt

Run make to build the PDF with pdfLaTeX. Run make check with Python 3.8
or later to reproduce the finite checks, using only the standard library.
The author’s checker enumerates squarefree divisors and signed arrays
with one and two blocks. The auditor’s independent checker verifies
240,000 coefficients, signed arrays through four blocks, equal prime
losses on CRT progressions, and prime-count laws on two finite periods.
