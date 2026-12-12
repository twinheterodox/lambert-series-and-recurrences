"""Check prime cubes, both changes of variable and the counts at all four signals."""
from itertools import combinations_with_replacement, product, combinations, count
from math import gcd, isqrt, prod


def prime(p):
    return p >= 2 and all(p % i for i in range(2, isqrt(p) + 1))


def large_primes(bound):
    # If x^((p-1)/2) = -1 mod p, the order mod every prime factor
    # is divisible by 2^e. Such a factor exceeds sqrt(p).
    power = 1 << bound.bit_length()
    for c in range(1, power, 2):
        p = c * power + 1
        if any(pow(x, (p - 1) // 2, p) == p - 1 for x in range(2, 9)):
            yield p


def add(pair, a, b):
    u, m = pair
    assert gcd(m, b) == 1
    return u + m * ((a-u)*pow(m, -1, b) % b), m*b


def main():
    # A depth-one collision and depth-two separation. New prime steps
    # are divisible by both cubes, and the second is also divisible by 7.
    core = (2, 3)
    d = (5, 11)
    q = (31, 653431)
    r = (7841221, 1876722352209471631021)
    a, b = q[1]-q[0], r[1]-r[0]
    factors = (2, 2, 3, 5, 13, 13, 13, 2113, 34297, 196455001)
    assert all(map(prime, core + d + q + r[:1] + factors))
    assert prod(factors) == r[1] - 1
    # Find an element of order r[1]-1, certifying primality.
    for g in range(2, 200):
        if pow(g, r[1]-1, r[1]) == 1 and all(pow(g, (r[1]-1)//p, r[1]) != 1 for p in factors):
            break
    else:
        raise AssertionError("Missing certificate")
    assert a % (prod(core)**3 * prod(d)**2) == b % (7*a*prod(q)**2) == 0
    rows = d+q+r
    crt = (0, 1)
    for p, residue in zip(rows, (0, 6*q[0]*r[0], 0, a*5*r[0], 0, b*5*q[0])):
        crt = add(crt, residue, p*p)
    tests = list(product(range(2), repeat=2))
    shifts = {}
    for l, i in tests:
        for j, k in product(range(2), (1, 2)):
            h = k*d[j]-6*j
            rho = q[i]*h-5*a*i
            shifts[l, i, j, k] = r[l]*rho-b*5*q[0]*l
    retained = {z for (*_, k), z in shifts.items() if k == 2}
    assert len(retained) == 8
    signals = [shifts[l, i, 0, 2] for l, i in tests]
    private = large_primes(max(max(retained)-min(retained), max(rows)))
    marks = tuple(next(private) for _ in tests)
    for p in core:
        assert len({t % (p**3) for t in signals}) == 1
        crt = add(crt, -signals[0], p**3)
    outsiders = (13, 17, 19)
    assert all(map(prime, outsiders))
    exponents = [(prod(f), frozenset(f)) for k in (1, 2, 3)
                 for f in combinations_with_replacement(core+marks+outsiders, k)]
    # Also enforce one excluded prime outside all four signals.
    assert len({z % 7 for z in signals}) <= 2
    crt = add(crt, next(c for c in range(7) if all((c+t) % 7 for t in signals)), 7)
    counter = chains = instances = 0
    for bits in product(range(2), repeat=4):
        root = crt
        for p, z, on in zip(marks, signals, bits):
            off = next(c for c in count() if all((c+t) % p for t in retained))
            root = add(root, -z if on else off, p**3)
        for target in range(4):
            for vals in product(range(4), repeat=3):
                state = root
                for p, v in zip(outsiders, vals):
                    state = add(state, p**v-signals[target], p**(v+1))
                n = sum(state)
                for idx, (l, i) in enumerate(tests):
                    outer, rem = divmod(n-b*5*q[0]*l, r[l])
                    assert not rem
                    inner, rem = divmod(outer-a*5*i, q[i])
                    assert not rem
                    for j in range(2):
                        start, rem = divmod(inner-6*j, d[j])
                        assert not rem and start >= 0
                        assert gcd(start+1, r[l]*q[i]*d[j]) == 1
                        assert (start+1)*r[l]*q[i]*d[j] == n+shifts[l, i, j, 1]
                        z = shifts[l, i, j, 2]
                        y, rem = divmod(n+z, r[l]*q[i]*d[j])
                        assert not rem and y == start+2 and gcd(y, prod(rows)) == 1
                        wanted = {marks[idx]} if bits[idx] and j == 0 else set()
                        assert {p for p in marks if y % p == 0} == wanted
                        if j == 0:
                            assert y % 7 != 0
                            assert y % prod(core)**3 == 0
                            assert all(y % p**3 == 0 for p in wanted)
                        chains += 1
                l, i = tests[target]
                y = (n+signals[target])//(r[l]*q[i]*d[0])
                local = set(core) | ({marks[target]} if bits[target] else set())
                assert all(y % p**v == 0 and y % p**(v+1) for p,v in zip(outsiders, vals))
                actual = [support for e, support in exponents if y % e == 0]
                assert sum(s <= local for s in actual) == (19 if bits[target] else 9)
                assert all(s <= local or s & set(outsiders) for s in actual)
                # Saturating all possible powers gives an upper bound, even
                # when an actual outsider appears to only the first power.
                for k in range(1, 4):
                    for O in combinations(outsiders, k):
                        z = frozenset(O)
                        v = sum(s-local == z for s in actual)
                        allowed = sum(s-local == z for _, s in exponents)
                        assert v <= allowed
                        assert allowed == (3+3*len(local)+len(local)*(len(local)-1)//2, 3+len(local), 1)[k-1]
                        instances += 1
                counter += 1
    print(f"16 bit vectors, four target signals, 64 outside valuation vectors, {counter} CRT samples")
    print(f"{chains} retained quotients, {instances} outside-support comparisons")
    print("All powers selected on the test primes. Inactive signal 9, active signal 19 (marked divisors only).")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions must be enabled")
    main()

