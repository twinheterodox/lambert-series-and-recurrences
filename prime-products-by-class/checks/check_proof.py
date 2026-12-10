"""Exact finite checks for the prescribed-prime-classes Lambert proof."""

from collections import Counter
from fractions import Fraction
from math import gcd, isqrt, prod


def check_array(blocks):
    K = 4 * blocks
    J = K + K * K
    radix = 10 * (J + 1)
    terms = [(0, 0, 1)]
    for block in range(blocks):
        place = radix ** (2 * block)
        for index, digit in enumerate((2, 3, radix, 1), 1):
            du = digit * place
            dv = (4 * block + index) * du
            terms += [(u + du, v + dv, -sign) for u, v, sign in terms]

    coefficient = Counter()
    for u, v, sign in terms:
        coefficient[u, v] += sign
    rows = [(u, v, weight) for (u, v), weight in coefficient.items() if weight]
    assert len(rows) == len({u for u, _, _ in rows}) == 12**blocks
    assert all(abs(sign) == 1 and 0 <= v <= K * u for u, v, sign in rows)
    assert coefficient[0, 0] == 1

    for k in range(1, K + 1):
        fibers = Counter()
        for u, v, sign in rows:
            fibers[k * u - v] += sign
        assert all(weight == 0 for weight in fibers.values())
    for k in range(K + 1, J + 1):
        assert len({k * u - v for u, v, _ in rows}) == len(rows)

    print(f'array K={K}, J={J}: {len(terms)} signed subsets, {len(rows)} surviving rows')


def crt(congruences):
    value, modulus = 0, 1
    for residue, prime_power in congruences:
        step = (residue - value) * pow(modulus, -1, prime_power) % prime_power
        value += step * modulus
        modulus *= prime_power
    return value, modulus


def next_class_prime(start, residue):
    candidate = start + 1
    candidate += (residue - candidate) % 4
    while any(candidate % d == 0 for d in range(3, isqrt(candidate) + 1, 2)):
        candidate += 4
    return candidate


def check_crt():
    # Two rows sharing their depth-one numerator. Both denominators contain a square.
    K, J, M = 2, 6, 2
    factors = [((13, 17, 29), (19, 23, 31)), ((37, 41, 53), (43, 47))]
    q = [prod(a) * prod(b) for a, b in factors]
    q[0] *= 13
    q[1] *= 43
    A = q[1] - q[0]
    B = [0, A]
    assert A > J and gcd(q[0], q[1]) == 1
    shifts = {(u, k): k * q[u] - B[u] for u in range(2) for k in range(1, J + 1)}
    assert shifts[0, 1] == shifts[1, 1]

    congruences = []
    for u, classes in enumerate(factors):
        residues = []
        for primes in classes:
            excess = len(primes) - M
            for index, p in enumerate(primes):
                depth = index // excess + 1 if excess else 0
                residues.append((-depth if 1 <= depth <= K else 0, p))
        t, radical = crt(residues)
        congruences.append((B[u] + q[u] * t, q[u] * radical))

    star = (0, K + 1)
    threshold = 2 * max(map(abs, shifts.values())) + max(q)
    marked = [next_class_prime(threshold, r) for r in (1, 3)]
    congruences.extend((-shifts[star], p) for p in marked)
    n0, W = crt(congruences)
    for period in (1, 2, 3):
        n = n0 + period * W
        for (u, k), rho in shifts.items():
            val, rem = divmod(n + rho, q[u])
            assert rem == 0
            if k <= K:
                lost = [sum(val % p != 0 for p in primes) for primes in factors[u]]
                assert lost == [M, M]
            else:
                assert gcd(val, W) == (prod(marked) if (u, k) == star else 1)
    print(f'CRT: two colors, two nonsquarefree denominators, {J} depths, three periods')


def check_moments():
    primes = (3, 5, 7, 11, 13)
    weights = {p: 2 if p % 4 == 1 else -3 for p in primes}
    period = prod(primes)
    counts = Counter()
    for t in range(period):
        argument = (8 + 34 * t + 4) // 2
        counts[sum(weights[p] for p in primes if argument % p == 0)] += 1

    independent = {0: Fraction(1)}
    variance = Fraction(0)
    correction = Fraction(0)
    for p, w in weights.items():
        prob = Fraction(1, p)
        var = prob * (1 - prob)
        updated = Counter()
        for value, mass in independent.items():
            updated[value] += (1 - prob) * mass
            updated[value + w] += prob * mass
        independent = updated
        variance += w**2 * var
        correction += w**4 * (2 * var - 12 * var**2)
    assert {v: Fraction(n, period) for v, n in counts.items()} == independent

    def difference_moment(degree):
        numerator = sum((x - y) ** degree * nx * ny for x, nx in counts.items()
                        for y, ny in counts.items())
        return Fraction(numerator, period**2)

    assert difference_moment(2) == 2 * variance
    assert difference_moment(4) == 12 * variance**2 + correction
    print(f'moments: {period} terms over one complete period, '
          f'{len(counts)} signed counts, exact second and fourth moments')


if __name__ == '__main__':
    for number_of_blocks in (1, 2, 3):
        check_array(number_of_blocks)
    check_crt()
    check_moments()
