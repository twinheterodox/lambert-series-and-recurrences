"""Check the deletion identity and the sparse case of the incidence argument."""
from itertools import combinations, combinations_with_replacement, permutations, product
from math import comb, gcd, prod


def terms(a, v, d, q, r):
    """A single exponent's contributions to F, G, J and w on the right."""
    assert gcd(v, d*q*r) == 1
    f = d*v % a == 0
    g = a % d == 0 and a % (d*d) != 0 and q*d*v % (a//d) == 0
    j = a % (d*q) == 0 and gcd(a//(d*q), d*q) == 1 and r*q*d*v % (a//(d*q)) == 0
    return f, g, j, a == d*q*r


def deletion():
    selected = (5, 12, 20, 25, 70, 385)
    example = [terms(a, 12, 5, 7, 11) for a in selected]
    assert tuple(map(sum, zip(*example))) == (3, 3, 2, 1)
    assert [a for a in selected if 12 % a == 0] == [12]
    primes = (2, 3, 5, 7, 11, 13)
    exponents = [prod(fs) for k in (1, 2, 3)
                 for fs in combinations_with_replacement(primes, k)]
    checks = 0
    for d, q, r in permutations(primes, 3):
        rest = [p for p in primes if p not in (d, q, r)]
        for powers in product(range(4), repeat=3):
            v = prod(p**k for p, k in zip(rest, powers))
            for a in exponents:
                f, g, j, w = terms(a, v, d, q, r)
                assert int(v % a == 0) == f - g + j - w
                checks += 1
    assert checks == 637440
    print(f"Deletion identity: {checks} individual contributions. Worked example: 3 - 3 + 2 - 1 = 1.")


def sparse():
    # Store prime sets as four-bit integers. Bits 0..13 of 'pattern' indicate
    # presence of the 14 nonempty supports of size at most three.
    vertices = (1, 2, 4, 8)
    weight = {s: (3 if s.bit_count() <= 2 else 1) for s in range(1, 15)}
    assert max(sum(w for s, w in weight.items() if not s & ~t)
               for t in range(16) if t.bit_count() <= 2) == 9
    accepted = cases = 0
    for pattern in range(1 << 14):
        supports = [s for s in weight if pattern & (1 << (s-1))]
        neighbors = {p: {s ^ p for s in supports if s & p and s != p}
                     for p in vertices}
        if any(len(neighbors[p] & neighbors[q]) >= 2 for p, q in combinations(vertices, 2)):
            continue
        accepted += 1
        for t in range(16):
            inside = [p for p in vertices if p & t]
            outside = [p for p in vertices if not p & t]
            bad1 = {x for x in outside if sum(not (s & ~t) for s in neighbors[x]) >= 2}
            bad2 = {x | y for x, y in combinations(outside, 2)
                    if sum((x | y) in neighbors[p] for p in inside) >= 2}
            size = len(inside)
            assert len(bad1) <= comb(size + comb(size, 2), 2)
            assert len(bad2) <= comb(size, 2)
            left = [x for x in outside if x not in bad1 and not any(x & pair for pair in bad2)]
            # Use the largest possible multiplicity on every present support.
            for k, upper in enumerate((6, 4, 1), start=1):
                for group in combinations(left, k):
                    assert sum(weight[s] for s in supports if s & ~t == sum(group)) <= upper
            cases += 1
    assert (accepted, cases) == (8768, 140288)
    print(f"Sparse incidence: {accepted} of 16384 patterns omit K(2,2), {cases} marked-set choices.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions must be enabled")
    deletion()
    sparse()
