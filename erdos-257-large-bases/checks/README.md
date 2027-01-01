# Exact checks for Erdős Problem 257 in all sufficiently large bases

Run the following command from the directory containing this guide, including after extraction from the verification archive. Python 3.10 or later suffices. The program needs only the standard library.

```sh
python3 -IB verify.py | diff -u expected.txt -
```

An empty diff means that the output matches the transcript. The program contains assertions. Use normal Python mode.

## What is checked

- **Rescaled tails, §2.1.** Take all 729 vectors of length six with entries in $\{0,1,2\}$, zero thereafter, at bases 2, 3, 5 and 10. Their divisor counts have a common period of 60. Compare a complete period summed as a geometric series with the exponent-by-exponent formula (1) at 120 successive cuts. Check the common fractional part for equal residues and the lower bound (2) at positive cuts with a positive later term. At cut zero the tail is the original sum.
- **The congruences, §4.** Reconstruct the two rows in the diagram, then use every $1\le a\le48$, $1\le J\le H\le8$, periods $1$ and $2^7 3^3\cdot47$, and inserted products $53$, $53^2$ and $53\cdot59$. Assemble the progressions by the Chinese remainder theorem. Check the common residue, the full fixed parts, the bound (8) away from $J$, and the bound for later gcds through position 128. The later checks include offsets divisible by primes of the inserted product.
- **Variable terms, §§2.2 and 4.3.** For $m\le72$, $a_0\le14$ and three pairs of cofactors, compare the full divisor counts with the sums left after the common terms cancel. The test weights are synthetic and vanish on the specified new products with small multiplier below $a_0$. There are two choices of multiplicity cap.
- **Repetitions, §6.1.** Model Lemma 7 with $B_0=2$, $R_0=1$, $R=2$ and five disjoint products. Allow one or two copies of each prime in the product, and vary $a_0,a,M,m$. Give all eligible terms on the unmarked side the extremal multiplicity $m$ and allow products of more than two new factors to carry the larger weight $M$.
- **Counting exponents, §§7.1–7.2.** Use six finite models with $A_*=6$, $X=t^k$, $\eta=1/k$, $t\in\{7,10,13\}$ and $k\in\{3,4\}$. Enumerate the eligible exponents through $3X$ and group them by interval, multiplier and number of large primes. Compare reciprocal sums exactly with group sizes. Check that every divisor exceeding the cap contains a large prime, then bound the number of exponents covered by multiples of $n^2+1$ for $n\ge3$. Counts in the transcript are pooled across the six models. A given exponent may occur in more than one model.
- **Inclusion–exclusion, Appendix A.** Two small ranges contain the primes $5,7,11$ and $13,17,19$. A repeated offset tests coincident residue exclusions. Check both product bounds with truncation order two at every residue of the full period, and compare the number of survivors with the product formula.

The calculations illustrate finite steps. They do not sample an infinite rational example, test the asymptotic sieve or give a numerical cutoff for the base.

The project-owned verification material is distributed under the Apache License, Version 2.0. The full license is in the repository root and the root of the verification archive.
