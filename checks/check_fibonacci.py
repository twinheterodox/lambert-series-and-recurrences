"""Exact checks for the conductor-three determinant and the Fibonacci specialization."""

from decimal import Decimal, localcontext
from fractions import Fraction
from functools import lru_cache
from math import prod

from sympy import Poly, QQ, Symbol, cyclotomic_poly
from sympy.polys.fields import field


def chi(n):
    return (0, 1, -1)[n % 3]


def pole_order(k, m, d):
    """Krisman, Definition 6.2. Cluster members are a = ell mod e in [1,m]."""
    e = d if d % 3 else d // 3
    order = 0
    for ell in range(1, min(m, e) + 1):
        size = 1 + (m - ell) // e
        for j in range(size):
            if d % 3:
                if j < size - 1 or 3 * ell >= d:
                    order += max(0, size + 1 - 2 * j)
            else:
                order += max(0, size - 2 - 2 * j)
    if d % 3 == 0:
        order += max(0, 2 * k - m - e - 1)
    return order


@lru_cache(None)
def cyclotomic_coefficients(d):
    z = Symbol("z")
    return tuple(map(int, Poly(cyclotomic_poly(d, z), z).all_coeffs()))


def normalization(k, m, base):
    one = base**0
    c = one
    for d in range(1, 6 * k + 1):
        order = pole_order(k, m, d)
        if order:
            phi = one - one
            for coefficient in cyclotomic_coefficients(d):
                phi = phi * base + coefficient
            c *= phi**order
    return c / base ** (3 * m * (m + 1) * (k - 1) // 2)


def determinant(matrix):
    a = [row[:] for row in matrix]
    one = a[0][0] ** 0
    result = one
    for j in range(len(a)):
        pivot = next((i for i in range(j, len(a)) if a[i][j]), None)
        if pivot is None:
            return one - one
        if pivot != j:
            a[j], a[pivot] = a[pivot], a[j]
            result = -result
        result *= a[j][j]
        for i in range(j + 1, len(a)):
            factor = a[i][j] / a[j][j]
            for u in range(j + 1, len(a)):
                a[i][u] -= factor * a[j][u]
    return result


def normalized_value(k, m, base, value):
    one = base**0
    poles = [base ** (3 * a) for a in range(1, m + 1)]
    mu = [0 * one] + [j * base**j / (one + base**j + base ** (2*j))
                       for j in range(1, 2*k-2)]
    entries = [0 * one for _ in range(2 * k - 1)]
    partial = 0 * one
    for a, pole in enumerate(poles, 1):
        for n in range(3*a - 2, 3*a + 1):
            if chi(n):
                partial += chi(n) * base**n / (base**n - one)**2
        residue = one / prod((one - pole / other for other in poles if other != pole),
                             start=one)
        moment = value - partial
        for j in range(2 * k - 1):
            entries[j] += residue * moment
            if j < 2 * k - 2:
                moment = pole * (moment - mu[j])
    matrix = [[entries[i+j] for j in range(k)] for i in range(k)]
    return normalization(k, m, base) * determinant(matrix)


def interpolate(values):
    """Recover the monomial coefficients from values at 0, ..., len(values)-1."""
    one = values[0] ** 0
    coefficients = [0 * one for _ in values]
    basis = [one]
    row = values[:]
    for j in range(len(values)):
        for i, a in enumerate(basis):
            coefficients[i] += row[0] * a
        row = [b - a for a, b in zip(row, row[1:])]
        basis = [((basis[i-1] if i else 0 * one) - j * a) / (j + 1)
                 for i, a in enumerate(basis + [0 * one])]
    return coefficients


def symbolic_checks():
    _, t = field("t", QQ)
    cases = [(2, 1), (2, 2), (3, 2)]
    for k, m in cases:
        values = [normalized_value(k, m, t, j) for j in range(m + 1)]
        coefficients = interpolate(values)
        for coeff in coefficients:
            assert coeff.denom == t.numer.ring.one
            assert all(c.denominator == 1 for c in coeff.numer.values())
        if (k, m) == (2, 1):
            assert coefficients == [t**2 * (t**2 + t + 1), -t * (t**2 - 1)**2]
        assert sum(c * (m+1)**i for i, c in enumerate(coefficients)) == normalized_value(k, m, t, m+1)
        print(f"Z[t,X] coefficients checked at (K,M)=({k},{m}), degree in t ≤ "
              f"{max(c.numer.degree() for c in coefficients)}")


def fibonacci_checks():
    t = Symbol("t")
    base = QQ.alg_field_from_poly(Poly(t*t - 7*t + 1, t), "b").unit
    one = base**0
    conj = one / base
    f = [0, 1]
    for _ in range(2 * 31):
        f.append(f[-1] + f[-2])
    for n in range(1, 32):
        assert 5 * f[2*n]**2 * base**n == (base**n - one)**2
    lower = sum(Fraction(chi(n), f[2*n]**2) for n in range(1, 31))
    upper = lower + Fraction(1, f[62]**2)
    assert Fraction("0.89083191213931631439087012") < lower < upper
    assert upper < Fraction("0.89083191213931631439087019")
    with localcontext() as context:
        context.prec = 28
        for label, value in [("lower", lower), ("upper", upper)]:
            print(f"X {label} truncation = {Decimal(value.numerator) / Decimal(value.denominator)}")
    count = 0
    for k in range(2, 7):
        m = 7 * k // 8
        for value in range(m + 2):
            left = normalized_value(k, m, base, value)
            right = normalized_value(k, m, conj, value)
            assert all(c.denominator == 1 for c in left.to_list() + right.to_list())
            norm = (left * right).to_list()
            assert len(norm) <= 1 and all(c.denominator == 1 for c in norm)
            count += 1
    print(f"{count} integral specializations checked at both roots of t² − 7t + 1")


def trace_checks():
    """Compare (T²-4) U_n² to b^n + b^(-n) - 2, where b + 1/b = T²-2."""
    for trace in range(3, 14):
        previous_u, u = 0, 1
        base_trace = trace**2 - 2
        previous_power, power = 2, base_trace
        for _ in range(24):
            assert (trace**2 - 4) * u**2 == power - 2
            previous_u, u = u, trace * u - previous_u
            previous_power, power = power, base_trace * power - previous_power
    print("264 exact checks of the conversion from recurrence trace to Lambert base")


if __name__ == "__main__":
    symbolic_checks()
    fibonacci_checks()
    trace_checks()
