"""Exact checks of mixed Lambert Hankel determinants over Q(b)[X].

Run with Python 3 and python-flint. No manuscript checker is imported.
Here x is the formal base b, so the poles in the s variable are x^(2a).
"""

from fractions import Fraction
from math import factorial, prod

from flint import fmpz_poly as Poly


x = Poly([0, 1])
one = Poly([1])


def exact_quotient(a, b):
    q, r = divmod(a, b)
    assert not r, "expected an exact polynomial division"
    return q


def determinant(matrix):
    """Fraction-free elimination over Z[x]."""
    mat = [row[:] for row in matrix]
    previous = one
    sign = 1
    for j in range(len(mat) - 1):
        pivot_row = next((i for i in range(j, len(mat)) if mat[i][j]), None)
        if pivot_row is None:
            return Poly()
        if pivot_row != j:
            mat[j], mat[pivot_row] = mat[pivot_row], mat[j]
            sign = -sign
        pivot = mat[j][j]
        for i in range(j + 1, len(mat)):
            for h in range(j + 1, len(mat)):
                value = pivot * mat[i][h] - mat[i][j] * mat[j][h]
                mat[i][h] = exact_quotient(value, previous)
        previous = pivot
    return sign * mat[-1][-1]


def cleared_moments(K, c3, c1):
    """Return H and polynomials A_k,B_k with H*L_X(s^k/F) = A_k X + B_k."""
    even = [x**(2*a) - 1 for a in range(1, K + 1)]
    odd = [x**(2*j + 1) - 1 for j in range(K - 1)]
    nodes = [x**(2*a) for a in range(1, K + 1)]
    H = x**(K*K) * prod((v**5 for v in even), start=one) * prod(odd, start=one)
    moments = [(c3*j*(j+1) + c1) * exact_quotient(H, v)
               for j, v in enumerate(odd)]
    h = [one] + [Poly() for _ in range(K-2)]
    for node in nodes:
        for j in range(1, len(h)):
            h[j] += node*h[j-1]

    slopes = [Poly() for _ in range(2*K-1)]
    constants = [sum((h[k-K-j] * moments[j] for j in range(k-K+1)), Poly())
                 for k in range(2*K-1)]
    for a, node in enumerate(nodes, start=1):
        derivative = prod((node-r for r in nodes if r != node), start=one)
        factor = exact_quotient(H, x**a * derivative)
        weighted_tail = Poly()
        for n in range(1, a+1):
            v = even[n-1]
            numerator = 2*c3*x**(3*n) + c1*x**n*v**2
            weighted_tail += exact_quotient(factor, v**3) * numerator
        power = one
        for k in range(2*K-1):
            slopes[k] -= power * factor
            constants[k] += power * weighted_tail
            power *= node
    common = H
    for p in slopes + constants:
        common = common.gcd(p)
    return (exact_quotient(H, common),
            [exact_quotient(p, common) for p in slopes],
            [exact_quotient(p, common) for p in constants])


def cap(K, d):
    e = d if d % 2 else d//2
    rank = max(0, K-1 - (d-1)//2) if d % 2 else 0
    if e > K:
        return rank
    old = 0
    raised = 0
    for r in range(1, e+1):
        m = 1 + (K-r)//e
        terms = [m+2-2*j for j in range(m if r == e else m-1)]
        old += sum(max(0, v) for v in terms)
        raised += sum(max(1, v) for v in terms) + int(r < e)
    if d == 1:
        assert raised == old + (K-2)//2 <= old + K-2
        return raised
    if d % 2 == 0:
        return min(old, 3*K)
    return min(old + rank, raised)


def coefficients_at_base(values):
    """Interpolate in X over Q from its values at X=0,...,K."""
    coeff = [Fraction(0) for _ in values]
    basis = [1]
    diffs = values[:]
    for j in range(len(values)):
        factor = diffs[0] / factorial(j)
        for h, u in enumerate(basis):
            coeff[h] += factor*u
        basis = [a-j*b for a, b in zip([0]+basis, basis+[0])]
        diffs = [b-a for a, b in zip(diffs, diffs[1:])]
    return coeff


def check(K, weight):
    H, slopes, constants = cleared_moments(K, *weight)
    common = H**K
    numerators = []
    for X in range(K+1):
        row = [s*X + c for s, c in zip(slopes, constants)]
        N = determinant([row[i:i+K] for i in range(K)])
        numerators.append(N)
        common = common.gcd(N)
    assert any(numerators)
    denom = exact_quotient(H**K, common)
    # At a nonconstant irreducible factor, interpolation in X divides only
    # by rational integers. Thus these evaluations detect the full pole.
    orders = {}
    factors = [x] + [Poly.cyclotomic(d) for d in range(1, 2*K+1)]
    for d, factor in enumerate(factors):
        order = 0
        while True:
            q, r = divmod(denom, factor)
            if r:
                break
            denom = q
            order += 1
        if d:
            assert order <= cap(K, d), (K, weight, d, order, cap(K, d))
            orders[d] = order
    assert denom.degree() == 0

    G = K*K*(K+1) - K*(K+1)*(K+2)//6
    for b in (2, 3, 6, 10):
        values = [Fraction(int(p(b)), int(H(b))**K) for p in numerators]
        correction = (-1)**(K*K) * b**(K*K*(K+1) - G)
        C = prod(int(factors[d](b))**cap(K, d) for d in orders)
        for coeff in coefficients_at_base(values):
            assert (coeff * correction * C).denominator == 1, (K, weight, b)
    return orders


if __name__ == "__main__":
    count = 0
    for K in range(2, 7):
        for weight in ((0, 1), (1, 0), (1, 1), (1, -2), (4, 1)):
            orders = check(K, weight)
            count += 1
            print(f"K={K}  (c3,c1)={weight}  orders d=1,2,3:"
                  f" {orders[1]}, {orders[2]}, {orders[3]}", flush=True)
    print(f"{count} symbolic determinants and {4*count} integer-base specializations passed.")

