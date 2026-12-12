"""Signed rows, ordered deletion and two exact congruence classes."""

from collections import defaultdict
from math import isqrt, prod


def projections(g):
    K, H = 4*g, 7*4*g
    radix = 10*(H+1)
    points = {(0, 0): 1}
    for i in range(g):
        for j, step in enumerate((2, 3, radix, 1), 1):
            a = step*radix**(2*i)
            updated = defaultdict(int)
            for (u, v), sign in points.items():
                updated[u, v] += sign
                updated[u+a, v+(4*i+j)*a] -= sign
            points = {uv: c for uv, c in updated.items() if c}
    assert len(points) == len({u for u, v in points}) == 12**g
    assert points[0, 0] == 1
    assert all(0 <= v <= K*u and abs(c) == 1 for (u, v), c in points.items())
    for k in range(1, H+1):
        sums = defaultdict(int)
        for (u, v), c in points.items():
            sums[k*u-v] += c
        if k <= K:
            assert not any(sums.values())
        else:
            assert len(sums) == len(points)
    return len(points)*H


def deletion():
    def word(n):
        return ''.join(c for p, c in [(3, 'R'), (5, 'B'), (7, 'R')] if n % p == 0)
    assert [word(840//p) for p in (3, 7)] == ['BR', 'RB']
    assert [word(399//p) for p in (3, 7)] == ['R', 'R']
    assert [(399//p) % 57 == 0 for p in (3, 7)] == [False, True]
    # A group of four equal projections can leave a nonzero signed sum
    # for G. Compare two samples with different outside factors.
    q = (11, 13, 17, 19)
    def signed(outside):
        z = prod(q)*outside
        return sum(sign*(5*int((z//p) % (11*17) == 0) + int((z//p) % 6 == 0))
                   for sign, p in zip((1, -1, 1, -1), q))
    assert signed(6) == signed(23) == -10


def prime(n):
    return n > 1 and all(n % p for p in range(2, isqrt(n)+1))


def crt(congruences):
    m, x = 1, 0
    for residue, modulus in congruences:
        x += m*((residue-x)*pow(m, -1, modulus) % modulus)
        m *= modulus
    return x+m


def congruences():
    # Two depths suffice to test a full example with actual prime rows.
    rows = [(0, 0, 1), (1, 1, -1), (3, 6, -1), (4, 7, 1)]
    H = 10
    A = 30
    a = next(x for x in range(81, 50000) if all(prime(x+A*i) for i in range(5)))
    q = [a+A*u for u, v, c in rows]
    hv = [[k*p-A*v for k in range(1, H+1)] for p, (u, v, c) in zip(q, rows)]
    low, top = min(map(min, hv)), max(map(max, hv))
    special = 3*a
    p0 = max(top-low+2, max(q)+1)
    marks = [p for p in range(p0, p0+500) if prime(p)][:2]
    assert len(marks) == 2
    between = [p for p in range(a, max(q)) if p not in q and prime(p)]
    constraints = [(A*v, p*p) for p, (u, v, c) in zip(q, rows)]
    for p in between:
        bad = {-h % p for row in hv for h in row}
        constraints.append((next(i for i in range(p) if i not in bad), p))
    count = 0
    for active in (False, True):
        n = crt(constraints + [((p**e-special) if active else -top-1, p**(e+1))
                               for e, p in enumerate(marks, 1)])
        for j in range(H):
            position = [row[j] for row in hv]
            assert (j < 2 or len(set(position)) == len(rows))
            for i, (u, v, c) in enumerate(rows):
                N = n + position[i]
                assert (n-A*v) % (q[i]**2) == 0
                assert N == q[i]*((n-A*v)//q[i]+j+1)
                group = [h for h, x in enumerate(position) if x == position[i]]
                if j < 2:
                    assert sum(rows[h][2] for h in group) == 0
                assert all(N % p for p in between)
                assert [h for h, p in enumerate(q) if N % p == 0] == group
                assert all(N % (p*p) for p in q)
                for e, p in enumerate(marks, 1):
                    if active and position[i] == special:
                        assert N % p**(e+1) == p**e
                    else:
                        assert N % p
                count += 1
    assert [(i, k) for i, row in enumerate(hv) for k, h in enumerate(row, 1)
            if h == special and k > 2] == [(0, 3)]
    return count


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    total = sum(projections(g) for g in range(1, 5))
    deletion()
    print(f'Rows: {total} projections at 1 to 4 blocks. Ordered deletion and signed comparison passed.')
    print(f'Congruences: {congruences()} positions across two progressions, including both mark exponents.')
