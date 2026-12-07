"""Test the partial-fraction identity in the direct quadratic proof.

That identity is linear in the moments and in Z. Use finite moment
sequences, and test each basis vector against the defining pole recurrence.
All operations take place in the rational field.
"""

from fractions import Fraction
from math import prod


def symmetric_coefficients(poles, degree):
    """Coefficients through degree d of product_a (1-r_a z)^(-1)."""
    values = [Fraction(1)] + [Fraction(0)] * degree
    for pole in poles:
        for n in range(1, degree + 1):
            values[n] += pole * values[n - 1]
    return values


def compare_entries(t, m):
    poles = [t**(3*a) for a in range(1, m + 1)]
    kappa = prod(poles)
    last_moment, last_entry = 6, 2*m + 4
    coefficients = symmetric_coefficients(poles, last_entry + last_moment)

    def h(index):
        return coefficients[index] if index >= 0 else Fraction(0)

    residues = [Fraction(1) / prod(1 - r/s for s in poles if s != r) for r in poles]
    count = 0
    for basis in range(last_moment + 1):
        z = int(basis == 0)
        nu = [0] + [int(j == basis) for j in range(1, last_moment + 1)]
        values = [z + sum(nu[j] * r**j for j in range(1, len(nu))) for r in poles]
        for k in range(last_entry + 1):
            # 1/F(s) = (-1)^M / kappa times the partial fractions of 1/D(s).
            direct = (-1)**m * sum(w * v for w, v in zip(residues, values)) / kappa
            expanded = sum(nu[j] * (h(k-m-j) - h(k-m+j))
                           for j in range(1, len(nu))) - z * h(k-m)
            if k == 0:
                expanded += (-1)**m * z / kappa
            assert expanded == direct, (t, m, basis, k)
            count += 1
            moment = nu[k] if k < len(nu) else 0
            values = [r * (v - moment) for r, v in zip(poles, values)]
    return count


if __name__ == "__main__":
    count = sum(compare_entries(t, m) for t in (Fraction(1, 2), Fraction(-2, 3))
                for m in range(1, 6))
    print(f"{count} exact comparisons of the direct conjugate entry formula")
