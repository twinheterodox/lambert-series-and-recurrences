# Exact checks for *The Mersenne subsum test at every polynomial depth*

Run from the paper directory or the root of the extracted archive.

```sh
python3 -I checks/check.py
```

Use Python 3.10 or later with the standard library. The verifier reads [the certificate](certificate.txt) beside it and uses integer arithmetic throughout. Assertions must be enabled. Compare standard output with [the expected output](expected-output.txt).

## How can 58 rows check more than a quintillion decisions?

Suppose the first impossible decision is at $n$. The observation at $y$ in Lemma 5 applies whenever $n\le y<2n$. Each row covers a whole interval of possible first failures. The verifier never generates the long expansion.

The file contains two kinds of records, in dependency order. Spaces separate integers. Prime factors are repeated according to multiplicity.

- **`p P g f1 ... ft`** gives the full factorization of $P-1$ and a witness $g$ of order $P-1$ modulo $P$. Each factor must already be proved prime. Trial division initializes the primes below 1000. The verifier checks the product and the order conditions in Section 2.
- **`y Y r J`** is followed by $J$ lines. Line $j$ factors $Y+j$. The verifier checks the product, generates all divisors and counts the proper divisors exceeding 32. Write $d_j$ for that count. The integer inequality it checks is

$$
\sum_{j=1}^J 2^{J-j}d_j + 2\big(\lfloor\sqrt{Y+J}\rfloor+3\big)
\le 2^J-2^{J-r}.
$$

Starting with $u=32$, each row must satisfy $u<Y\le 2u+1$. This covers $(u,Y]$ and allows $u$ to advance to $Y$. The final endpoint is **1,355,712,646,745,076,480**. The checks include 1,353 factorizations and 2,627 order witnesses.

For $2^{-k}$ with $k\ge 32$, no first failure can occur through $k$. A row covering a later first failure would have $Y>k$, so the positive representative of $2^Y2^{-k}$ modulo one would be 1.

To recover the family of words, number the 100,003 bits starting at 1. Set bits 1 through 31 to zero and the last bit to one. For each row set bit $1+((Y+j-2)\bmod 100003)$ to one for $1\le j\le r$. The verifier checks primality of the period, the absence of conflicts and the count of 99,749 free positions. These words occur after a leading fractional zero.

## Runs on two grids

For $D=16$ the denominators are 131070 and 131074. Around each center take every even shift from $-32$ to $32$. The verifier uses a common integer denominator and checks that each new remainder lies in $[0,2^{-i}]$, a subset of the admissible interval.

| Centers | Distinct odd numerators | Decisions over both signs |
| --- | ---: | ---: |
| The original 29 centers | 130 | 66,560 |
| The 128 centers with prefix 101 | 160 | 81,920 |

For the first calculation, flip at most two of the seven low bits of 129 to obtain $j$. The centers are $2j+1$. The original center 259 gives both fractions in lowest terms.

For the example in Section 8 take $a=155649+2s$ with $0\le s<128$. The seven bits just above the units bit vary freely. The verifier checks that the union of the runs consists of all odd integers from 155617 to 155935. It requires every search to start by taking 1, skipping $1/3$ and taking $1/7$, and to continue through decision 256. It checks that 155649 shares a factor with 131070 and that 155651 is coprime to both denominators.

## Checks of the proof

- **Placing a run.** For all 510 binary decision prefixes of lengths one through eight, the verifier chooses a dyadic interval inside the required prefix interval. It tests both endpoint words, both denominators and both extreme shifts $h=\pm16$, giving 4,080 checks of the initial placement and the two phases in Section 8. The target increases with the word and shift. This calculation concerns the prescribed initial decisions only.
- **The interval recursion in Section 3.** For six failure positions and 16 prefixes apiece, plant a remainder of $2^{-n}+2^{-2n-1}$ in the gap. The checking program verifies the gap bounds, compares each definite answer with the known overshooting word and requires an undecided answer at the chosen root. The small parameters $m=100$, $L=28$, $N=520$ and $X=1040$ exercise the recursion at reduced precision.

The certificate is part of the proof of Proposition 4. The other finite checks illustrate the method. The general counting theorems are proved analytically. None of the finite checks decides infinite survival.

## License

The project-owned code and data are distributed under the Apache License, Version 2.0. The full text is in `LICENSE` at the archive root or at the root of the source repository.
