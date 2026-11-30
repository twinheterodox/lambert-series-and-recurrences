Prime Lambert sums at powers of one base
twinheterodox
Prepared with Codex
November 29, 2026

For an infinite set P of primes put L_P(x) = Σ_{p∈P} 1/(x^p−1).
Fix an integer b ≥ 2. For arbitrary infinite prime sets P₁, P₂, …,
the numbers 1, L_{P₁}(b), L_{P₂}(b²), … are linearly independent over ℚ.
The sets may coincide, overlap, or have convergent reciprocal sums.
Theorem 1 determines all rational sums with bounded integer weights
at finitely many powers of b. Section 6 gives the corresponding
independence result for distinct cyclotomic denominators.

Read output/pdf/prime-lambert-sums-at-powers.pdf.
Edit paper/prime-lambert-sums-at-powers.tex.

From the directory containing this README, run

    make
    make check

The build uses GNU Make, pdfLaTeX, Latin Modern, microtype, the AMS
packages, booktabs, geometry, xcolor, and hyperref. The checks use
Python 3.9 or newer and its standard library.

The three programs in checks/ verify the signed projections and
dilation identities, exact tails on finite residue grids, and the
first variance crossings for three selections of primes. They also
compare a direct sum of cyclotomic fractions with its expansion as
periodic prime weights. The infinite-support and limiting arguments
are in the manuscript.

paper/build-record.json identifies the build used for the reader PDF.
sources/references.txt records the mathematical antecedents.
review/scope.txt records the scope of the collaboration review and independent audit.
