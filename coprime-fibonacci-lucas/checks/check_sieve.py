"""Finite Bonferroni bounds and conditional residue counts on complete periods."""

from fractions import Fraction
from itertools import product
from math import comb, prod


def bounds(hits, orders):
    upper = [sum((-1)**k*comb(y, k) for k in range(a+1))
             for y, a in zip(hits, orders)]
    gap = [comb(y, a) for y, a in zip(hits, orders)]
    u = prod(upper)
    return u-sum(g*prod(upper[:i]+upper[i+1:]) for i, g in enumerate(gap)), u


def box_test():
    count = 0
    for orders in product((2, 4, 6), repeat=3):
        for hits in product(range(11), repeat=3):
            lo, hi = bounds(hits, orders)
            assert lo <= int(not any(hits)) <= hi
            count += 1
    return count


def progressions():
    # A full period in a non-reduced progression. Short truncations
    # let us observe nonzero Bonferroni gaps in small examples.
    blocks = ((3, 5, 7), (11, 13, 17))
    primes = sum(blocks, ())
    shifts = ((1, 2), (-1, 2), (0, 3))
    modulus = prod(primes)
    checked = 0
    for s in (1, 2, 3):
        forbidden = {}
        for j, block in enumerate(blocks, 1):
            for p in block:
                forbidden[p] = {(-a*k-c) % p for a, c in shifts[:s]
                                for k in range(1, min(j, p//(2*s))+1)}
                assert 2*len(forbidden[p]) <= p
        expected = prod(p-len(forbidden[p]) for p in primes)
        freq = {p: [0]*p for p in primes}
        hist = [[0]*4 for _ in range(4)]
        for i in range(modulus):
            n = 4 + 8*i
            x = sum(n % p in forbidden[p] for p in blocks[0])
            y = sum(n % p in forbidden[p] for p in blocks[1])
            hist[x][y] += 1
            if x == y == 0:
                for p in primes:
                    freq[p][n % p] += 1
        assert hist[0][0] == expected > 0
        lo, hi = 0, 0
        for x, y in product(range(4), repeat=2):
            a, b = bounds((x, y), (2, 2))
            lo += hist[x][y]*a
            hi += hist[x][y]*b
        assert lo <= expected <= hi
        for p in primes:
            for residue, n in enumerate(freq[p]):
                actual = Fraction(n, expected)
                target = 0 if residue in forbidden[p] else Fraction(1, p-len(forbidden[p]))
                assert actual == target and actual <= Fraction(2, p)
                checked += 1
    return checked


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    print(f"{box_test():,} pointwise tests of the three-block bounds.")
    print(f"{progressions()} exact conditional residue probabilities in three complete periods.")
