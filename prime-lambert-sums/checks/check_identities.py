"""Exact finite examples for the proof of independence of prime Lambert sums."""

from fractions import Fraction
from itertools import combinations, product
from math import comb, lcm, prod


def check_interpolation():
    degree = 101
    n = degree + 1
    denominator = lcm(*range(1, n))
    # The derivatives at 1 of the Lagrange basis at nodes 1-j/n,
    # multiplied by a common denominator.
    coefficients = [n * sum(denominator // j for j in range(1, n))]
    coefficients.extend(
        n * (-1) ** j * comb(degree, j) * (denominator // j) for j in range(1, n)
    )
    for k in range(n):
        value = sum(a * (n - j) ** k for j, a in enumerate(coefficients))
        assert value == k * n**k * denominator, k


def cube(base, directions, height):
    dimension = len(directions)
    vertices, shifts = {}, []
    for eps in product((0, 1), repeat=dimension):
        p = base + sum(e * v for e, v in zip(eps, directions))
        b = sum(j * e * v for j, (e, v) in enumerate(zip(eps, directions), 1))
        vertices[p] = b
        for h in range(1, height + 1):
            coefficient = Fraction((-1) ** sum(eps), 2 ** (dimension + h))
            shifts.append(((dimension + h) * p - b, coefficient))
    assert len({s for s, _ in shifts}) == len(shifts)
    assert sum(c for _, c in shifts) == 0
    return vertices, shifts


def local_values(prime, weight, shifts):
    return [
        weight * sum((c for s, c in shifts if (n + s) % prime == 0), Fraction())
        for n in range(prime)
    ]


def mean(values):
    values = list(values)
    return sum(values, Fraction()) / len(values)


def check_mixed_moments():
    vertices, shifts = cube(5, (2,), 2)
    first, step = 30, 210
    assert all((first - b) % p == 0 for p, b in vertices.items())
    x, y = local_values(11, -3, shifts), local_values(13, 3, shifts)
    assert mean(v**2 for v in x) == Fraction(45, 352)
    assert mean(v**2 for v in y) == Fraction(45, 416)
    points = range(first, first + step * 11 * 13, step)
    for a, b in product(range(5), repeat=2):
        actual = mean(x[n % 11] ** a * y[n % 13] ** b for n in points)
        expected = mean(v**a for v in x) * mean(v**b for v in y)
        assert actual == expected, (a, b)


def prime_factors(n):
    factors = set()
    divisor = 2
    while divisor * divisor <= n:
        while n % divisor == 0:
            factors.add(divisor)
            n //= divisor
        divisor += 1
    if n > 1:
        factors.add(n)
    return factors


def check_conditioned_cube():
    vertices, shifts = cube(11, (2, 6), 2)
    primes = set(vertices)
    for (s, _), (t, _) in combinations(shifts, 2):
        primes.update(prime_factors(abs(t - s)))
    first, step = 953736630, prod(primes)
    assert step == 6469693230
    assert all((first - vertices.get(p, 0)) % p == 0 for p in primes)
    for p, b in vertices.items():
        for k in range(1, 21):
            count = sum((first + step * j + k * p - b) % (p * p) == 0 for j in range(p))
            assert count == 1, (p, k)
    x, y = local_values(37, 1, shifts), local_values(43, -1, shifts)
    points = range(first, first + step * 37 * 43, step)
    second_moment = mean((x[n % 37] + y[n % 43]) ** 2 for n in points)
    assert second_moment == Fraction(25, 6364)


if __name__ == "__main__":
    check_interpolation()
    check_mixed_moments()
    check_conditioned_cube()
    print("PASS: 102 interpolation identities, 25 mixed moments, 80 square counts")
    print("PASS: signed second moment over 1,591 progression points = 25/6364")
