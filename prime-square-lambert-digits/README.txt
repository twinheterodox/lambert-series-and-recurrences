Frequencies of digit blocks in sparse Lambert sums
twinheterodox
Prepared with Codex
November 30, 2026

Read output/pdf/prime-square-lambert-digits.pdf.
Edit paper/prime-square-lambert-digits.tex.

For each integer base b >= 2 and infinite set D of pairwise coprime
exponents with summable reciprocals, the paper gives the limiting
frequency of every finite digit block in the sum of 1/(b^d - 1) over D.
All blocks have positive frequency, although the expansion is nonnormal.

For signed integer weights with sum |a_d|/d finite, a second formula
allows common factors among exponents. In an irrational sum, every
block that occurs even once has positive limiting frequency.

In the binary example X = sum over primes p of 1/(2^(p^2) - 1),
the limiting proportion of ones lies between 383422/1000000 and
385089/1000000. A short inequality also proves the strict bias
below one half.

Build and verify

From this directory run

    make
    make check

The PDF uses pdfLaTeX, Latin Modern, microtype, the AMS packages,
booktabs, geometry, xcolor, and hyperref. The checks require Python 3.9
or newer and NumPy. Both checkers work offline.

    python3 -B checks/certify_frequency.py
    python3 -B checks/crosscheck.py

The first program processes primes in increasing order, checks all four
integers in the certificate table, and gives the interval in millionths.
The second checks the opening digits, the finite residue model and the
enclosure, using a different integer calculation for the grid update.
The manuscript proves convergence, full support and singularity.

sources/references.txt describes the literature comparisons.
review/scope.txt records which arguments and computations were checked.
paper/build-record.json identifies the verified reader PDF build.
