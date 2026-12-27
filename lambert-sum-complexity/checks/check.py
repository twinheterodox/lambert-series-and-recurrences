"""Exact finite examples for Prime patterns in rational Lambert sums."""
from fractions import Fraction
from itertools import combinations, product
from math import gcd, prod
from collections import Counter


def subsets(group):
    return [frozenset(c) for i in range(len(group)+1) for c in combinations(group, i)]


def signed_zero():
    # F(n) = b [n=1] - (b-1). Check its finite base-b sums exactly.
    limit = 128
    mu = [1] * (limit + 1)
    for p in range(2, limit + 1):
        if all(p % i for i in range(2, p)):
            for d in range(p, limit + 1, p):
                mu[d] *= -1
            for d in range(p*p, limit + 1, p*p):
                mu[d] = 0
    tests = 0
    for b in (2, 3, 10):
        total = Fraction(0)
        for n in range(1, limit + 1):
            count = sum(b*mu[d] - (b-1)*(d == 1)
                        for d in range(1, n+1) if n % d == 0)
            assert count == b*(n == 1) - (b-1)
            total += Fraction(count, b**n)
            assert total == Fraction(1, b**n)
            tests += 1
    return tests


def two_rows():
    shifts = [[31*j + 5*(x*x - (7-2*j)*x) for x in range(1, 5)]
              for j in (1, 2, 3)]
    assert shifts == [[11, 1, 1, 11], [52, 52, 62, 82], [93, 103, 123, 153]]
    n = 30 + 41**2 * (30 * pow(41**2, -1, 71**2) % 71**2)
    step = (41*71)**2
    for shift in (93, 153):
        t = (-(n + shift) * pow(step, -1, 73)) % 73
        y = n + t*step
        assert y % 41**2 == 30 and y % 71**2 == 60
        w, rem = divmod(y+11, 41*71)
        assert rem == 0 and gcd(w, 41*71) == 1
        assert (y-30)//41 + 1 == 71*w and (y-60)//71 + 1 == 41*w
        assert [h for h in (93, 153) if (y+h) % 73 == 0] == [shift]
    return len(shifts)


def reflections():
    tests = 0
    k = 5
    # At B=1 in the polynomial ring with one extra indeterminate, h=j+v*z.
    # A digit is x+q*z. Compare all three coefficients after projecting it.
    boxes = [list(product(xs, range(-3, 4))) for xs in (range(1, 4), range(3, 7))]
    strings = list(product(*boxes))
    for v, j in product(range(-1, 2), range(1, 10)):
        d = 2*k+3-2*j

        def digit(x, q):
            return x*x-d*x, 2*x*q-d*q+2*v*x, q*q+2*v*q

        def out(pair):
            return tuple(a+1000*b for a, b in zip(digit(*pair[0]), digit(*pair[1])))

        counts = Counter(map(out, strings))
        for pair in strings:
            available = sum((d-x, -2*v-q) in box for box, (x, q) in zip(boxes, pair))
            assert counts[out(pair)] == 2**available
            assert j <= k or counts[out(pair)] == 1
            tests += 1
    return tests


def projection():
    # Three lists of two primes and one extra prime on the same terminal integer.
    lists = ((2, 3), (5, 7), (11, 13))
    pool = sum(lists, ()) + (17,)
    terminal = prod(pool)
    sets = subsets(pool)
    tests = 0
    for seed in range(13):
        def f(d):
            return ((d*d + seed*d + seed) % 23) % 2
        for path in product(*lists):
            answer = sum(f(prod(u)) for u in sets if (terminal//prod(path)) % prod(u) == 0)
            projected = sum(f(prod(u)) for u in sets if u.isdisjoint(path))
            assert answer == projected
            # Restoring labels, then counting divisors meeting the earlier labels.
            y = terminal//prod(path)
            rhs = 0
            for j, p in enumerate(path):
                y *= p
                rhs += (-1)**j * sum(f(prod(u)) for u in sets
                                      if y % prod(u) == 0 and set(path[:j]) <= u)
            rhs += (-1)**len(path) * sum(f(prod(u)) for u in sets if set(path) <= u)
            assert answer == rhs
            tests += 1
    return tests


def size_filter():
    # Four blocks of sizes 1,2,1,2. An integer encodes a subset of a block.
    # Work exactly with sums of powers of a primitive seventh root z.
    widths = (1, 2, 1, 2)
    q = sum(widths) + 1
    tests = 0
    for x in product(*(range(1 << t) for t in widths)):
        w = [i.bit_count() for i in x]
        # One product plus two balanced terms, both crossing the split 01|23.
        def pair(i, j):
            return 1 + x[i]*x[j]
        value = (prod(1+a for a in x) + pair(0, 2)*pair(1, 3)
                 + pair(0, 3)*pair(1, 2))
        for r, s in product(range(4), repeat=2):
            coeff = [0]*q
            for u, v in product(range(q), repeat=2):
                phases = (u*w[0], u*w[1], v*w[2], v*w[3])
                offset = -u*r - v*s
                coeff[(offset+sum(phases)) % q] += prod(1+a for a in x)
                for i, j in ((2, 3), (3, 2)):
                    left, right = phases[0]+phases[i], phases[1]+phases[j]
                    coeff[(offset+left+right) % q] += pair(0, i)*pair(1, j)
            keep = (sum(w[:2]), sum(w[2:])) == (r, s)
            coeff[0] -= q*q*value*keep
            # The difference vanishes by 1 + z + ... + z^6 = 0.
            assert len(set(coeff)) == 1
            tests += 1
    return tests


def switches():
    tests = 0
    for r in range(1, 5):
        groups = [tuple(range(3*i, 3*i+3)) for i in range(r)]
        for seed in range(7):
            def f(u):
                return (prod(z+1 for z in u)+sum(u)*seed) % 7 - 3 if len(u) <= r else 0
            target = sum(f(t) for t in product(*(g[1:] for g in groups)))
            for cofactor in ((), (20,), (20, 21)):
                total = 0
                for bit in product((0, 1), repeat=r):
                    pool = sum((g if z else g[:1] for z, g in zip(bit, groups)), cofactor)
                    count = sum(f(u) for u in subsets(pool) if len(u) <= r)
                    total += (-1)**(r-sum(bit))*count
                assert total == target
                tests += 1
    return tests


def slots():
    tests = 0
    for modulus in range(2, 60):
        units = [u for u in range(1, modulus) if gcd(u, modulus) == 1]
        for b in units:
            corrected = [(u, pow(b*u, -1, modulus)) for u in units]
            assert all((b*u*v) % modulus == 1 for u, v in corrected)
            assert sorted(v for _, v in corrected) == units
            assert sum(Fraction(u*u+v, len(units)) for u, v in corrected) == sum(
                Fraction(u*u+u, len(units)) for u in units)
            tests += len(units)
    return tests


if __name__ == "__main__":
    print("Signed divisor-sum prefixes:", signed_zero())
    print("Depths in the two-row example:", two_rows())
    print("Two-place reflection comparisons:", reflections())
    print("Path projections and iterated divisor identities:", projection())
    print("Two-size restrictions with crossing divisions:", size_filter())
    print("Mixed differences, including extra cofactor primes:", switches())
    print("Pairs of compensating residues:", slots())
