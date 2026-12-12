"""Finite checks for the signed rows, projections and third moments."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product


def signed(g, H):
    K = 4*g
    Q = 10*(H+1)
    rows = Counter({(0, 0): 1})
    for k in range(1, K+1):
        v, t = divmod(k-1, 4)
        c = (2, 3, Q, 1)[t]*Q**(2*v)
        for (j, gamma), s in list(rows.items()):
            rows[j+c, gamma+k*c] -= s
        rows = Counter({r: s for r, s in rows.items() if s})
    assert len(rows) == len({j for j, _ in rows}) == 12**g
    assert rows[0, 0] == 1
    for k in range(1, H+1):
        fibers = Counter()
        for (j, gamma), s in rows.items():
            fibers[k*j-gamma] += s
        if k <= K:
            assert not any(fibers.values())
        else:
            assert len(fibers) == len(rows)
    return len(rows)


def box(gens, n):
    vals = {0}
    for g in gens:
        vals = {x + j*g for x in vals for j in range(-n, n+1)}
    return vals


def reflections():
    # Dependent generators and widely separated generators, all multiples of 10.
    total = 0
    for gens in [(10, 20, 30), (10, 10**30+10, 20), (10, 70, 110)]:
        vset = box(gens, 1)
        z = vset
        n = 1
        while True:
            bigger = box(gens, n+1)
            if 4*len(bigger) <= 5*len(z):
                break
            z, n = bigger, n+1
        for v in vset:
            assert 4*len(z & {v-x for x in z}) >= 3*len(z)
            assert 4*len({v*x-x*x for x in z}) <= 3*len(z)
            assert len({(v+1)*x-x*x for x in z}) == len(z)
            total += 1
    print(f"Second reflection: {total} residuals on three sets of generators.")


def first():
    R, a, A = 40, 11, 10
    digits = range(-R, R+1)
    for e in range(-2, 3):
        for k, t in product(range(1, 8), range(1, 5)):
            h = k*a + A*e
            vals = {h*(z+R)-t*a*z-A*z*z for z in digits}
            if k == t:
                assert 4*len(vals) <= 3*len(digits)
            else:
                assert len(vals) == len(digits)
    print("First reflection: 140 digit projections.")


def moments():
    # Count exact survivor frequencies under one CRT period.
    ps = (2, 3, 5, 7, 11)
    survivors = [r for r in range(2310) if all(r % p for p in ps)]
    for j in range(1, 4):
        direct = sum(sum((n+1) % p == 0 for p in ps) ** j for n in survivors)
        expected = Fraction()
        for factors in product(ps, repeat=j):
            prob = Fraction(1)
            for p in set(factors):
                prob /= p-1
            expected += prob
        assert direct == expected * len(survivors)
    for j in range(1, 8):
        for hits in range(0, 25):
            from math import comb
            c = sum((-1)**i*comb(hits, i) for i in range(2*j))
            assert c <= (hits == 0) <= c + comb(hits, 2*j)
    print(f"First three CRT moments on {len(survivors)} survivors and 175 truncation bounds.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so assertions are enabled.")
    print("Signed rows through depth 128:", *(signed(g, 128) for g in range(1, 5)))
    first()
    reflections()
    moments()
