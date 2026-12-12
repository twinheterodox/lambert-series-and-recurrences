"""Check recurrence expansions, residue weights and the common numerator."""

from itertools import product
from math import gcd, lcm

# a+b*phi, where phi**2 = phi+1.
ZERO, ONE, ROOT = (0, 0), (1, 0), (-1, 2)
PAIRS = ((ZERO, ZERO), (ONE, ROOT), (ONE, (1, -2)),
         (ZERO, (-2, 1)), ((1, 1), (2, -1)))


def add(x, y):
    return x[0] + y[0], x[1] + y[1]


def scale(n, x):
    return n*x[0], n*x[1]


def mul(x, y):
    a, b = x
    c, d = y
    return a*c + b*d, a*d + b*c + b*d


def binet():
    count = 0
    f, f1, luc, luc1, z = 0, 1, 2, 1, ONE
    for n in range(202):
        if n % 2:
            z2 = mul(z, z)
            denom = add(ONE, scale(-1, mul(z2, z2)))
            for u, v in PAIRS:
                t = mul(ROOT, u)
                c1, c3 = add(v, t), add(v, scale(-1, t))
                assert (c1 == c3 == ZERO) == (u == v == ZERO)
                num = mul(z, add(c1, mul(z2, c3)))
                assert mul(denom, add(scale(luc, u), scale(f, v))) == scale(f*luc, num)
                count += 1
        z = mul(z, (-1, 1))
        f, f1, luc, luc1 = f1, f+f1, luc1, luc+luc1
    return count


def grouping():
    # Compare direct cofactor expansion with periodic functions of the exponent.
    indices, size = (9, 25, 7, 11), 495
    count = 0
    for choices in product(PAIRS, repeat=len(indices)):
        direct = [ZERO]*(size+1)
        grouped = [ZERO]*(size+1)
        for n, (u, v) in zip(indices, choices):
            t = mul(ROOT, u)
            for i in range(1, size//n+1, 2):
                direct[n*i] = add(direct[n*i], add(v, scale((-1)**(i//2), t)))
            row = (ZERO, add(v, t), ZERO, add(v, scale(-1, t)))
            weights = tuple(row[(n*k) % 4] for k in range(4))
            for k in range(n, size+1, n):
                grouped[k] = add(grouped[k], weights[k % 4])
        assert direct[1:] == grouped[1:]
        count += size
    return count


def permutations():
    for n in range(1, 200, 2):
        for i in range(1, 65):
            k = n*i
            hits = [j for j in range(4) if
                    (k % 4 == j and n % 4 == 1) or
                    ((k-j-2) % 4 == 0 and n % 4 == 3)]
            assert hits == [(k-(n-1)) % 4]
    count = 0
    for q in range(1, 81):
        for n in range(1, q+1):
            if gcd(n, q) == 1:
                assert sorted((n*i) % q for i in range(1, q+1)) == list(range(q))
                count += 1
    return count


def powers():
    ds = (1, 2, 3, 4, 6, 12)
    q = lcm(*ds)
    for row in product((-1, 0, 1), repeat=len(ds)):
        c = [0]*(q+1)
        for d, a in zip(ds, row):
            for i in range(d, q+1, d):
                c[i] += a
        assert any(c) == any(row)
        if any(row):
            i = next(j for j, a in enumerate(row) if a)
            assert c[ds[i]] == row[i]
        for b in (2, 3, 5):
            assert sum(a*((b**q-1)//(b**d-1)) for d, a in zip(ds, row)) == sum(
                c[i]*b**(q-i) for i in range(1, q+1))
    return 3**len(ds)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    print(f"{binet()} exact weighted Fibonacci and Lucas identities.")
    print(f"{grouping():,} comparisons for 625 assignments on 9, 25, 7 and 11.")
    print(f"6,400 four-series terms and {permutations():,} residue permutations.")
    print(f"{powers()} coefficient vectors for six powers of the base.")
