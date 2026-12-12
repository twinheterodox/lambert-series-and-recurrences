"""Finite tests of the offsets and the decoding equations, with integer bases."""

from itertools import count, islice, product
from math import gcd, isqrt, lcm, prod


def offset(d, h, r, b):
    j = r
    while 2*d*b*j <= h:
        j *= b
    assert h < 2*b*d*j and 2*d*j <= h and j % (b-1) == r % (b-1)
    return d*j


def positions(limit, q, r):
    return {d: offset(d, limit**2, r, q+1)
            for d in range(1, limit+1) if gcd(d, r*(q+1)) == 1}


def check_offsets():
    checks = 0
    for q in range(1, 17):
        for r in range(1, q+1):
            offsets = positions(144, q, r)
            assert len(set(offsets.values())) == len(offsets)
            for d, (e, h) in product(offsets, offsets.items()):
                assert (h % d == 0) == (e % d == 0)
                if h % d == 0:
                    assert 1 <= h//d <= 144**2//d
                checks += 1
    return checks


def crt(equations):
    a, m = 0, 1
    for b, n in equations:
        a += m*((b-a)*pow(m, -1, n) % n)
        m *= n
    return a+m


def prime_list(bound, size):
    def prime(n):
        return all(n % d for d in range(2, isqrt(n)+1))
    return list(islice((n for n in count(bound+1) if prime(n)), size))


def recover(q, r, limit, base):
    # Small test populations, two marks per chosen divisor, independent of
    # the asymptotic size M_e. Restrict to three divisors for exhaustive tests.
    H = limit**2
    b = q+1
    B = (2*limit+1)*H + 1
    ps = prime_list(B, 16)
    small = [p for p in (2, 3, 5, 7, 11, 13) if q % p][:2]
    fixed = (small[0]*ps[0], small[1]**2)
    Q = q*lcm(*range(1, limit+1))*prod(fixed)
    offsets = dict(islice(positions(limit, q, r).items(), 3))
    assert len(offsets) == 3
    marks = {e: (ps[2*i+1]**2, ps[2*i+2]**3) for i, e in enumerate(offsets)}
    rest = (ps[7]**2, ps[8]*ps[9], ps[10], ps[11]**3)
    # A single nonzero residue for the marked group, with signed noise.
    target = tuple(-int((i-r) % q == 0) for i in range(q))
    noise = tuple(2*(-1)**i for i in range(q))
    weights = {v: target for group in marks.values() for v in group}
    weights.update({v: noise for v in fixed+rest})
    weights[rest[0]] = target
    assert all(gcd(q, v) == 1 for v in weights)
    assert all(gcd(v, u) == 1 for v in weights for u in weights if v != u)
    # Generate polynomials as functions of the cofactor. Direct block
    # evaluation below uses the actual quotient and divisibility at N/d+j.
    coeffs = {v: tuple(row[(v*i) % q] for i in range(q)) for v, row in weights.items()}
    tests = 0
    for vector in product(range(3), repeat=len(offsets)):
        prog = [(0, Q)]
        for e, t in zip(offsets, vector):
            for i, v in enumerate(marks[e]):
                prog.append((-(offsets[e] if i < t else H+limit*H+1), v))
        # Force extra divisors, including one at a marked offset.
        prog.extend(zip((-offsets[1], -12, -12, -H), rest))
        N = crt(prog)
        assert all((N-a) % m == 0 for a, m in prog)
        R = {(h, u): sum((N+h) % v == 0 and weights[v] == u for v in rest)
             for h in range(1, H+1) for u in (target, noise)}
        record = {}
        for d in offsets:
            m, length = N//d, H//d
            assert m*d == N and m % q == 0 and all(m % v == 0 for v in fixed)
            total = 0
            for j in range(1, length+1):
                k = m+j
                val = sum(coeffs[v][(k//v) % q] for v in weights if k % v == 0)
                total = base*total + val
            record[d] = total
        decoded = {}
        for d in reversed(offsets):
            value, length = record[d], H//d
            for j in range(1, length+1):
                known = sum(weights[v][j % q] for v in fixed if j % v == 0)
                recorded = sum(row[j % q]*R[d*j, row] for row in (noise, target))
                value -= (known+recorded)*base**(length-j)
            for e, t in decoded.items():
                if e % d == 0:
                    j = offsets[e]//d
                    value -= t*target[j % q]*base**(length-j)
            diag = target[r % q]*base**(length-offsets[d]//d)
            decoded[d], rem = divmod(value, diag)
            assert rem == 0
        assert tuple(decoded[d] for d in offsets) == vector
        tests += 1
    return tests


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    assert (offset(1, 100, 1, 5), offset(3, 100, 1, 5)) == (25, 15)
    assert (100-25, 100-15, 100//3-15//3) == (75, 85, 28)
    print(f"{check_offsets():,} offset divisibility comparisons for periods 1 through 16.")
    cases = sum(recover(q, r, 16, b) for q in (1, 2, 3, 4, 5, 6, 8)
                for r in range(1, q+1) for b in (2, 3))
    print(f"{cases:,} prescribed vectors recovered at bases two and three.")
