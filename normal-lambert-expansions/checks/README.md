# Finite checks for Normal Lambert expansions and sparse recovery

Run these commands in the directory containing this file, either in the repository or after extracting the archive.

~~~sh
python3 -IB verify.py > observed.txt
diff -u expected.txt observed.txt
~~~

Python 3.10 or later with the standard library suffices. An empty diff and a successful exit indicate agreement. Use normal assertion mode. The program needs no network access and no random input.

## What the examples check

- **Sections 1 and 2.** Compute both six-digit remainders and the lower bound on the probability of the prefix 003011. For $1/2$ enumerate all four-symbol prefixes through length 9 in base two and six-symbol prefixes through length 6 in bases two and three. Compare direct enumeration to the decomposition $a_i=B_i+bD_i$. The first calculation uses a strict lower bound on remaining capacity, the second a strict upper bound. Matching counts remove boundary uncertainty. Lemma 6 and the normality proof give the continuations.
- **Lemmas 5 and 6.** Check coverage by the placement intervals and separation of the sums at four equally spaced free positions for $2\le b\le10$ and $2\le k\le8$. Check the widths and right endpoints of gaps created at levels 3 through 6 after a two-place prefix. The tests use geometric upper and lower bounds on the unused tail.
- **Lemma 8.** Enumerate the paths in the figure and verify that only direct division by 11 can read free digit 241. Then take $v=58344$ and the prime divisors 11, 13 and 17. With window length 5 and prefix cutoff 1000, vary the three inputs at 5305, 4489 and 3433 simultaneously. Recompute the phase for ten choices of $(b,k)$ and two offsets, using zero prefixes and targets 1 and $1/37$. Every unit change contributes $1/b$ modulo one. The entire histogram matches the threefold cyclic convolution, including cases without exact cancellation. The examples test isolation and averaging only. They do not require the asymptotic bounds on prime sizes or a successful candidate prefix.
- **Sections 5.1 to 5.4.** Take $(J,H)$ from $(1,6),(3,8),(5,12)$ and $2\le d\le1000$ with largest prime power exceeding $4H$. Construct the two actual residues for each squarefree divisor of the remaining part of $d$. Verify their gcds and the coprimality of all residual factors through $H$. Compute the coefficient of each digit after Möbius inversion. These checks do not test sieve asymptotics.
- **Section 6.1.** Enumerate every difference of length six with entries from $-3$ to $3$ whose Lambert sum vanishes. The six nonzero relations all affect position 2 and require a difference of magnitude 3. The two with first entry zero involve precisely positions 2, 3 and 6.
- **Section 7.** For four alphabets, check the shift identity modulo one on all words of length four. Count interleaved words at each possible offset within two consecutive columns for five pairs $(q,r)$. These are finite combinatorial and arithmetic identities, without an assumption about an infinite word.

## The 165 observations in Section 5.5

The two reading positions are 56080 and 776800. For each of the following twelve integers on each side, factor off the part supported on primes through 17. Enumerate the divisors of the whole integer and subtract those of the small part. The union of the remaining divisors gives the positions to be observed. The transcript lists each position and its value once. To compute a reading, count that value every time its position divides the relevant integer. The two lists have 91 and 76 entries, with two positions in common.

The exact bound on the sum of the two discarded tails includes every offset from 13 through 39 individually. Beyond 39 use $\tau(y+j)\le y+j$. The bound holds for all records in the four-symbol alphabet.

### Constructing a test record of sum one half

For $n$ through $N=776812$ use a moving cutoff $n+L$ with $L=30$. Put $F_n(t)=\sum_{i\mid t,\ i\le n}a_i$. Immediately after choosing $a_n$, the integer stored as **value** equals

$$
V_n=2^{n+L-1}-\sum_{t=1}^{n+L}2^{n+L-t} F_n(t).
$$

When position $n$ is reached, subtract the new digit times the sum of the integer weights at its multiples through the cutoff. For the next step double the integer and subtract the previous digits' contribution to the one new column. The array **repeated** keeps those contributions by adding each digit to its later multiples.

The first six digits are $0,0,3,0,1,1$. At later positions the rule takes the integer quotient of the pre-choice value by $2^L$, less one. This rule supplies one test prefix. The program checks every digit is allowed, compares with exact rational remainders through 64 and checks the final truncated integer by a second calculation modulo $1000000007$.

At the final cutoff $T=N+L$, the true remainder multiplied by $2^T$ lies between $V_N-3(T+2)$ and $V_N$. Indeed the omission is bounded by $3\sum_{j\ge1}(T+j)2^{-j}$. The lower endpoint is positive and the upper one is less than $3\cdot2^L$, below the total scaled capacity of the remaining terms. Thus the prefix has a normal continuation by Lemma 6 and Sections 3–4. Only the prefix is computed.

The observations give $4096(C_{y_-}-C_{y_+})=48221-23137\equiv508\pmod{4096}$. The nearest multiple of 512 is 512. Recovery yields 1, which matches the withheld entry at position 17.

The calculations illustrate the proofs. They do not certify normality of an infinite word, distribution of primes or correctness of the theorems. Project-owned verification material is distributed under the Apache License, Version 2.0, in the included LICENSE.
