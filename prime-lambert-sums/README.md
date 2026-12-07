# Signed prime Lambert sums and independence in arithmetic progressions

twinheterodox<br>
Prepared with Codex

[Read the paper (PDF)](output/pdf/prime-lambert-sums.pdf) · [LaTeX source](paper/prime-lambert-sums.tex)

Give each prime $p$ a sign $\varepsilon_p\in\{-1,1\}$. Theorem 1(i) proves that the sum $\sum_p \varepsilon_p/(2^p-1)$ is irrational for every choice of signs. Theorem 1(ii) proves that for each modulus $d\ge 2$, the sums over primes in the reduced residue classes, together with $1$, are linearly independent over $\mathbb Q$. Corollary 3 determines all rational linear relations across moduli.

## Reproducing the paper and its checks

Run `make -B` from this directory to rebuild the seven-page PDF. The build uses GNU Make and pdfLaTeX with Latin Modern, microtype, the AMS packages, enumitem, geometry, xcolor, and hyperref.

Run `make check` with Python 3.9 or later. Both programs use the standard library.

- The [manuscript checker](checks/check_identities.py) verifies 102 interpolation identities, 25 mixed moments, and 80 square-divisibility counts. On the four-vertex example it obtains the signed second moment $25/6364$ over all $37\cdot43$ residue pairs.
- The [independent checker](checks/independent_checks.py) reproduces those calculations by a second method. It also verifies 90 periodic-tail identities, 10,000 cases of the divisor expansion, and four exact rational corrections under refinement of the modulus.

The [review record](review/scope.txt) describes the mathematical and exposition audits. The [source notes](sources/references.txt) identify the published results used in the proof.

## Papers on Lambert series

### Prime exponents and prime products

- [Signed prime Lambert sums and independence in arithmetic progressions](output/pdf/prime-lambert-sums.pdf)
- [Prime Lambert sums at powers of one base](https://github.com/twinheterodox/lambert-series-and-recurrences/tree/main/prime-lambert-sums-at-powers)
- [Lambert sums over products of distinct primes](https://github.com/twinheterodox/lambert-series-and-recurrences/tree/main/prime-product-lambert-sums)

### Sparse exponents and digit frequencies

- [Rational relations among sparse Lambert sums](https://github.com/twinheterodox/lambert-series-and-recurrences/tree/main/sparse-lambert-sums)
- [Frequencies of digit blocks in sparse Lambert sums](https://github.com/twinheterodox/lambert-series-and-recurrences/tree/main/prime-square-lambert-digits)

### Odd indices and algebraic bases

- [Linear independence of two odd-index Lambert sums](https://github.com/twinheterodox/lambert-series-and-recurrences/tree/main/odd-index-lambert-sums)
- [Lambert values at algebraic bases](https://github.com/twinheterodox/lambert-series-and-recurrences)

## License

Project-owned material in this repository, including the corresponding files in earlier public versions and downloads, is available under the [Apache License, Version 2.0](LICENSE). Third-party material retains its own terms. Existing license grants continue to apply.
