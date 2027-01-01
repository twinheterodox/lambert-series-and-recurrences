# Exact checks for How many copies are needed for a rational Lambert sum?

From the directory containing this file, use Python 3.10 or later in normal mode. The calculations need only the standard library.

~~~sh
python3 -IB verify.py | diff -u expected.txt -
~~~

An empty diff means the transcript agrees. The assertions check the calculations themselves. The same command works in the extracted archive.

## What the program checks

1. **Opening example and diagram.** For bases 2 through 1,000 compute the first four choices for $1/b$ by rational arithmetic. Reconstruct the seven rows and eight columns of the diagram in §2.1 by divisibility.
2. **The two grids, §2.2.** Use every pair $2\le b\le10$, $1\le m\le4$. Put $s=m+1$, $y=2s-1$ or $2s$. For every positive multiple of $1/b^y$ through $1/b^m$, clear denominators and run the greedy choices through position $y$ or until a gap is certified. At $s$ a remainder greater than $b^{-s}+b^{-2s-1}$ certifies a gap by the tail inequality in §2.2. In every other case the final remainder lies in $(0,b^{-y}]$. If $A$ is the base-$b$ integer formed by the choices at $s,\ldots,y$, check that the numerator equals $A+1$ on the first grid and $A+\lfloor A/b^s\rfloor+1$ on the finer one. Check that the finer grid misses exactly the numerators $k(b^s+1)$ for $1\le k<b$. This covers 249,564 and 2,227,584 grid entries respectively, including the 180 omissions. The checks stop at the denominator exponent and make no claim of infinite survival at these small bases.
3. **First failures.** At each position $2\le n\le 16000$, find a prime $n<p<2n$ giving a strict bound below one on the right side of (5), under the assumption of a first failure. For the positive remainder term use $1/(b^2-1)$. For the other term use the full divisor count as in (6). At $b=7$, multiply by $b^{36}$, retain the summands with $1\le j\le35$ and use $\tau(p+j)\le p+j$ thereafter. The scaled tail bound is $p+36+1/(b-1)$, rounded up to the next integer. Every summand before scaling decreases for $b\ge7$, so the same cuts work throughout this range of bases.
4. **Four places.** Subtract divisor indicators for $hp^2,hp,p^2,p$ with signs $+,-,-,+$ for all 110 ordered pairs of distinct primes at most 31. Only the indicator of $hp^2$ remains.
5. **Simultaneous congruences.** Use eight primes, three exponents, two product labels, two polynomial degrees and the first 130 offsets, giving 12,480 local cases. Test the prescribed valuation and the bounds by the squared numerators in Lemma 7. Then assemble both rows of (18) for each $1\le c\le48$ and $D$ equal to 1 or $2^{10}3^3\cdot17$. These 192 checks use residue representatives. The representatives need not be prime. The test verifies the exact parts and coprimality of the quotients, without testing prime distribution.
6. **The common rule.** Compute the bits from (27) backwards from successive primes. Check the divisor sums and recompute (26) by Möbius inversion. Independently compare with the greedy algorithm through position 1,200 for $m=1,2,3,4,5,8,13,32,101$ and $b=97,128,211,257,512$. The count of 53,155 comparisons starts at $m+1$ for each run. In units of $b^{-1225}$, enclose each reciprocal by consecutive integers and keep both bounds on the exact remainder. At each step the two bounds force the same digit and certify a positive remainder below $b^{-n}$.

## Appendix A

The block calculation uses the ten triples $(b,m,y)$ given by $m=2$, $y=7$, $b=7,8,9,10,11,13$ and by $m=3$, $y=9,10$, $b=7,8$. For each triple, enumerate all multiplicity prefixes from $s=m+1$ through $y$. For the prefix value $P$ in units of $b^{-y}$, the integer $A+D(H)+1$ from the appendix is within $(P,P+1]$. The next integer exceeds $P+b^y w_y$, a strict upper bound on all continuations of this prefix. The prefix value is nonintegral except for the zero prefix. This checks exactly which positive grid numerators survive through $y$. After truncation at $b^{y-m}$ the program compares the omitted count to the formula in Proposition 9. The ten grids have 4,041,456 prefixes and 1,379 missing numerators.

The second calculation checks 251,976 blocks across 162 grids. Take $b=7,8,10$, every $1\le m\le9$ and all $2m+1\le y\le3m+1$. Fix the digits through $\lfloor y/2\rfloor$. Subtract the integer contribution of the first occurrences. The excess increases in every remaining digit, so the all-zero and all-maximal suffixes bound it throughout the block. The program checks those extremes, the jumps between blocks and the final cutoff. These grids overlap the exhaustive tests and are counted separately.

The script establishes finite assertions. The prime estimates, existence of infinite expansions, lower bound for the required number of copies and asymptotic range of the digit rule have mathematical proofs in the paper. No numerical cutoff on the base for the infinite assertions is claimed.

The project-owned verification material is licensed under the Apache License, Version 2.0. The full license is in the accompanying LICENSE file.
