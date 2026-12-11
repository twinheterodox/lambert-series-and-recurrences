"""Independent finite checks for the fourteen-page December 11, 2026 prime-pair draft.

Run with Python 3.10+ and assertions enabled. Only the standard library is used.
"""

from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product
from math import gcd, isqrt, lcm, prod


def inner_rows(groups):
    K = 4 * groups
    H = K**6
    radix = 10 * (H + 1)
    rows = {(0, 0): 1}
    for block in range(groups):
        for slope, digit in zip(range(4 * block + 1, 4 * block + 5), (2, 3, radix, 1)):
            step = digit * radix**(2 * block)
            updated = Counter(rows)
            for (u, v), sign in rows.items():
                updated[u + step, v + slope * step] -= sign
            rows = {point: sign for point, sign in updated.items() if sign}

    assert len(rows) == len({u for u, _ in rows}) == 12**groups
    assert rows[0, 0] == 1 and set(rows.values()) == {-1, 1}
    assert all(0 <= v <= K * u and 0 <= u < radix**(2 * groups) for u, v in rows)
    for k in range(1, K + 1):
        fibers = Counter()
        for (u, v), sign in rows.items():
            fibers[k * u - v] += sign
        assert all(balance == 0 for balance in fibers.values())

    # Two distinct rows can collide only at the single rational slope dv/du.
    # This checks every retained depth through H without scanning H repeatedly.
    for (u, v), (u1, v1) in combinations(sorted(rows), 2):
        slope, remainder = divmod(v1 - v, u1 - u)
        assert remainder or not K < slope <= H
    return len(rows)


def outer_digits():
    cases = 0
    for radius in range(20, 141):
        n = 2 * radius + 1
        allowed = range(-radius, radius + 1)
        for e in range(-(radius // 20), radius // 20 + 1):
            images = {e * z - z * z for z in allowed}
            # The involution z -> e-z has one fixed point exactly when e is even.
            paired_inputs = n - abs(e) - int(e % 2 == 0)
            assert len(images) == n - paired_inputs // 2
            assert 4 * len(images) <= 3 * n
            cases += 1

    values = range(-20, 21)
    radix = 65_537
    rows = [(x + 20 + radix * (y + 20),
             7 * x + 30 * x**2 + radix * (14 * y + 30 * y**2))
            for x, y in product(values, repeat=2)]
    assert len({u for u, _ in rows}) == len(rows) == 1681
    totals = []
    for k, e in product(range(1, 5), (-1, 0, 1)):
        h = 7 * k + 30 * e
        totals.append(len({h * u - v for u, v in rows}))
    assert totals == [861] * 6 + [1681] * 6
    return cases, totals


def division_identities():
    primes = (2, 3, 5, 7, 11)
    edges = list(combinations(primes, 2))

    def induced_edge_mask(value):
        return sum(1 << i for i, (p, t) in enumerate(edges) if value % (p * t) == 0)

    cases = 0
    original_order = 0
    for d, q in permutations(primes, 2):
        residual = [p for p in primes if p not in (d, q)]
        for exponents in product(range(3), repeat=3):
            m = prod(p**e for p, e in zip(residual, exponents))
            before = induced_edge_mask(d * m)
            after = induced_edge_mask(m)
            incident = sum(1 << i for i, edge in enumerate(edges) if d in edge)
            neighbors = incident & induced_edge_mask(q * d * m)
            own_pair = 1 << edges.index(tuple(sorted((d, q))))
            for chosen in range(1 << len(edges)):
                right = ((chosen & before).bit_count() - (chosen & neighbors).bit_count()
                         + bool(chosen & own_pair))
                assert (chosen & after).bit_count() == right
                cases += 1
                original_order += (d, q) == (2, 3)
    return original_order, cases


def crt(conditions):
    value, modulus = 0, 1
    for residue, period in conditions:
        assert gcd(period, modulus) == 1
        step = (residue - value) * pow(modulus, -1, period) % period
        value += modulus * step
        modulus *= period
    return value, modulus


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def two_layer_example():
    # A small construction using the actual lifts. K=1, H=3 exemplifies
    # the identities, outside the theorem's quantitative choice K=4g.
    inner = [(5, 0), (11, 6)]  # (d_u, B_u)
    x0, w0 = crt([(B, d * d) for d, B in inner])
    step = lcm(w0, 30)
    uv = [(z + 1, 5 * z + 6 * z * z) for z in (-1, 0, 1)]
    alpha = next(a for a in range(53, 10000) if all(prime(a + step * u) for u, _ in uv))
    outer = [(alpha + step * u, step * v) for u, v in uv]
    h_all = {k * d - B for d, B in inner for k in (1, 2, 3)}
    fixed = [(alpha * x0, w0)]
    for q, c in outer:
        t = next(t for t in range(q) if all((t + h) % q for h in h_all))
        fixed.append((c + q * t, q * q))
    rho = {(i, u, k): q * (k * d - B) - c
           for i, (q, c) in enumerate(outer)
           for u, (d, B) in enumerate(inner) for k in (1, 2, 3)}
    late = {pos: h for pos, h in rho.items() if pos[2] >= 2}
    all_offsets = set(late.values())
    assert len(all_offsets) == len(late) == 12
    assert len({rho[i, 0, 1] for i in range(3)}) == 2
    signals = [rho[i, 0, 2] for i in range(3)]
    center = 2
    fixed.append((-alpha * 10, center))

    # Both sizes of exceptional primes used in the proof are represented.
    allowed = {}
    for p in (3, 7):
        allowed[p] = [t for t in range(p) if all((t + h) % p for h in signals)]
        assert 2 * len(allowed[p]) >= p
    lower_bound = max(all_offsets) - min(all_offsets) + 1
    marks = []
    p = max(lower_bound, max(q for q, _ in outer), len(all_offsets)) + 1
    while len(marks) < 6:
        if prime(p):
            marks.append(p)
        p += 1
    inactive = {p: next(t for t in range(p) if all((t + h) % p for h in all_offsets))
                for p in marks}

    samples = 0
    for bits in product((0, 1), repeat=3):
        mark_classes = []
        for j, p in enumerate(marks):
            i = j // 2
            mark_classes.append((-signals[i] if bits[i] else inactive[p], p))
        for r3, r7 in product(allowed[3], allowed[7]):
            n, w = crt(fixed + mark_classes + [(r3, 3), (r7, 7)])
            n += w  # all starts positive
            for (i, u, k), offset in rho.items():
                q, c = outer[i]
                d, B = inner[u]
                x, rem = divmod(n - c, q)
                assert rem == 0 and x % w0 == x0
                m, rem = divmod(x - B, d)
                assert rem == 0 and m >= 0
                value = m + k
                assert n + offset == q * d * value
                assert (x + k * d - B) % q and value % d
                if k == 1:
                    continue
                assert all(value % a for a, _ in inner + outer)
                is_signal = u == 0 and k == 2
                expected = set(marks[2 * i:2 * i + 2]) if bits[i] and is_signal else set()
                assert {p for p in marks if value % p == 0} == expected
                if is_signal:
                    assert value % center == 0 and value % 3 and value % 7
            samples += 1
    return [q for q, _ in outer], samples


def block_variance():
    blocks = ((2, 3, 5), (7, 11, 13))
    edges = [a * b for block in blocks for a, b in combinations(block, 2)]
    period = lcm(*edges)
    counts = Counter(sum(n % a == 0 for a in edges) for n in range(1, period + 1))
    mean = sum(Fraction(1, a) for a in edges)
    empirical_mean = Fraction(sum(k * v for k, v in counts.items()), period)
    variance = sum(v * (k - mean)**2 for k, v in counts.items()) / period
    exact = sum(Fraction(1, lcm(a, b)) for a, b in product(edges, repeat=2)) - mean**2
    assert mean == empirical_mean and variance == exact and variance <= 5 * mean
    return period, mean, variance


if __name__ == "__main__":
    print("Inner row counts for g=1,2,3:", [inner_rows(g) for g in (1, 2, 3)])
    cases, totals = outer_digits()
    print("Single-digit cases:", cases, "| Two-place image sizes:", totals)
    print("Two-division identities, original orientation and all orientations:", division_identities())
    print("Two-level CRT example (outer primes, complete sampled classes):", two_layer_example())
    print("Block example (period, mean, variance):", block_variance())
