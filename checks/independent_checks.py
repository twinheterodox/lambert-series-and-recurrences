"""Independent audit of the odd-index Lambert determinant. Requires python-flint.

Use the basis F/(s-r_i). Only the diagonal has a proper fraction, so all
dependence on the undetermined sum X is carried by a diagonal matrix.
The manuscript's checkers are neither run nor imported.
"""
from fractions import Fraction as Q
from functools import cache
from itertools import combinations
from math import comb, gcd, prod

from flint import fmpq, fmpq_mat, fmpz_poly


def product_polynomial(roots):
    """Ascending coefficients of the monic polynomial with these roots."""
    coefficients = [1]
    for r in roots:
        new = [0] * (len(coefficients) + 1)
        for j, coefficient in enumerate(coefficients):
            new[j] -= r * coefficient
            new[j + 1] += coefficient
        coefficients = new
    return coefficients


def divide_exact(a, b):
    quotient, remainder = divmod(a, b)
    assert not remainder
    return quotient


def denominator_exponents(k):
    exponents = []
    for order in range(1, 2 * k + 1):
        period = order if order % 2 else order // 2
        rank = max(0, k - 1 - (order - 1) // 2) if order % 2 else 0
        if period > k:
            exponents.append(rank)
            continue
        old = raised = 0
        for l in range(1, period + 1):
            size = len(range(l, k + 1, period))
            for j in range(size):
                weight = size + 2 - 2 * j
                if l < period and j == size - 1:
                    weight = 0
                old += max(0, weight)
                raised += max(1, weight)
        if order == 1:
            cap = old + k - 2
        elif order % 2:
            cap = min(old + rank, raised)
        else:
            cap = min(old, 3 * k)
        exponents.append(cap)
    return exponents


def pencil(base, k, c, h):
    symbolic = isinstance(base, fmpz_poly)
    cyclotomics = [fmpz_poly.cyclotomic(d) for d in range(1, 2 * k + 1)]
    if not symbolic:
        cyclotomics = [int(p(base)) for p in cyclotomics]
    caps = denominator_exponents(k)
    common = prod(p ** m for p, m in zip(cyclotomics, caps))
    # D clears all partial sums and all polynomial moments up to k-2.
    D = prod(p ** (3 if d <= k or d % 2 == 0 else 1)
             for d, p in enumerate(cyclotomics, 1))
    entry_scale = D * base ** k
    moments = [(c * j * (j + 1) + h) * divide_exact(entry_scale, base ** (2*j+1) - 1)
               for j in range(k-1)]
    roots = [base ** (2*a) for a in range(1, k+1)]
    cumulative = 0
    diagonal = []
    constant = [[0] * k for _ in range(k)]
    for i, r in enumerate(roots):
        a = i + 1
        cumulative += (h * base**a * divide_exact(D, r-1)
                       + 2*c * base**(3*a) * divide_exact(D, (r-1)**3))
        others = roots[:i] + roots[i+1:]
        derivative = prod(r-other for other in others)
        multiplier = base ** (k-a) * derivative
        diagonal.append(-D * multiplier)
        # Polynomial quotient of G_i(s)/(s-r_i) by synthetic division.
        g = product_polynomial(others)
        quotient = [0] * (k-1)
        quotient[-1] = g[-1]
        for j in range(k-3, -1, -1):
            quotient[j] = g[j+1] + r * quotient[j+1]
        assert g[0] + r * quotient[0] == derivative
        constant[i][i] = (sum(v*z for v, z in zip(quotient, moments))
                          + multiplier * cumulative)
        for j in range(i):
            poly = product_polynomial(root for l, root in enumerate(roots) if l not in (i, j))
            constant[i][j] = constant[j][i] = sum(v*z for v, z in zip(poly, moments))
    vander = prod(roots[i]-roots[j] for i in range(k) for j in range(i))
    # Includes the original D_K/F factor, the basis determinant squared,
    # the common cyclotomic denominator and division by the base content.
    loss = k*(k+1)*(k+2)//6
    numerator = (-1)**(k*k) * base**loss * common
    denominator = entry_scale**k * vander**2
    return constant, diagonal, numerator, denominator, caps


def polynomial_det(matrix):
    """Fraction-free elimination in the one-variable polynomial ring."""
    matrix = [row[:] for row in matrix]
    n = len(matrix)
    if n == 0:
        return fmpz_poly([1])
    previous = 1
    sign = 1
    for i in range(n-1):
        pivot = next((j for j in range(i, n) if matrix[j][i]), None)
        if pivot is None:
            return fmpz_poly()
        if pivot != i:
            matrix[i], matrix[pivot] = matrix[pivot], matrix[i]
            sign *= -1
        current = matrix[i][i]
        for j in range(i+1, n):
            for l in range(i+1, n):
                matrix[j][l] = divide_exact(matrix[j][l]*current-matrix[j][i]*matrix[i][l], previous)
        previous = current
    return sign * matrix[-1][-1]


def cleared_coefficients(base, k, c, h):
    matrix, diagonal, numerator, denominator, caps = pencil(base, k, c, h)
    if isinstance(base, int):
        neg = fmpq_mat([[fmpq(-entry, diagonal[i]) for entry in row]
                        for i, row in enumerate(matrix)])
        coefficients = []
        for z in neg.charpoly().coeffs():
            scaled = z * prod(diagonal)
            assert scaled.denom() == 1
            coefficients.append(divide_exact(int(scaled.numer())*numerator, denominator))
    else:
        # In det(A+X diag(d)), choose the X terms and take the complementary
        # principal minor of A. Compute the entire polynomial over Z[base].
        coefficients = [fmpz_poly() for _ in range(k+1)]
        for size in range(k+1):
            for kept in combinations(range(k), size):
                minor = [[matrix[i][j] for j in kept] for i in kept]
                slopes = prod(diagonal[i] for i in range(k) if i not in kept)
                coefficients[k-size] += slopes * polynomial_det(minor)
        coefficients = [divide_exact(z*numerator, denominator) for z in coefficients]
    assert coefficients[-1]
    return coefficients, caps


def pole_orders(cleared, caps):
    gcd = cleared[-1]
    for p in cleared[:-1]:
        gcd = gcd.gcd(p)
    orders = []
    for d in (1, 2, 3):
        factor = fmpz_poly.cyclotomic(d)
        valuations = 0
        f = gcd
        while f:
            quotient, remainder = divmod(f, factor)
            if remainder:
                break
            f = quotient
            valuations += 1
        orders.append(max(0, caps[d-1] - valuations))
    return orders


def determinant_checks():
    cases = [(b, k, u, v) for b in (2, 3, 6) for k in range(2, 9)
             for u, v in ((1, 0), (0, 1), (-1, 1), (-9, 1), (3, -2))]
    cases += [(b, k, -9, 1) for b in (2, 3, 6) for k in (9, 10)]
    cases += [(12, k, -25, 1) for k in (4, 7, 9)]  # v_2(12) > 1, P(2)=0
    count = 0
    for b, k, u, v in cases:
        values, _ = cleared_coefficients(b, k, 4*v, u+v)
        count += len(values)
    print(f"Integer bases: {len(cases)} determinant polynomials, {count} exact coefficient tests.")
    x = fmpz_poly([0, 1])
    symbolic_count = specializations = 0
    for k in range(2, 7):
        for c, h in ((0, 1), (1, 0), (1, 1), (1, -2), (4, 1)):
            cleared, caps = cleared_coefficients(x, k, c, h)
            print(f"K={k} (c,h)=({c},{h}) poles at orders 1, 2, 3: {pole_orders(cleared, caps)}")
            symbolic_count += 1
            for base in (2, 3, 6, 10):
                values, _ = cleared_coefficients(base, k, c, h)
                assert [p(base) for p in cleared] == values
                specializations += 1
    print(f"{symbolic_count} symbolic determinants, {specializations} exact specializations.")


def mesh_cost(m, floor):
    if m < 4:
        return 4*(m-1) + floor
    return (m+3)**2//4 + (m-2)//2 * floor


def line(x, y, X, Y):
    slope = (Y-y)/(X-x)
    return y-slope*x, slope


def integral_x_times_line(segment, lo, hi):
    a, b = segment
    return a*(hi**2-lo**2)/2 + b*(hi**3-lo**3)/3


def closed_form_check():
    # Integral of x times the line through the nodes at 1/(m+1) and
    # 1/m for m >= 3. Clear 48*m^3*(m+1)^3 in the telescoping identity.
    m = fmpz_poly([0, 1])
    def y_numerator(m, parity):
        return 2*m*m+16*m+7+parity  # equals 8*m*y_m
    def primitive_numerator(m, parity):
        return 4*m*m+(23+parity)*m+7+parity  # equals 24*m^3*R_m
    for parity in (-1, 1):
        segment = (m*(3*m+1)*y_numerator(m+1, -parity)
                   + (m+1)*(3*m+2)*y_numerator(m, parity))
        telescope = (2*(m+1)**3*primitive_numerator(m, parity)
                     - 2*m**3*primitive_numerator(m+1, -parity)
                     + 4*(1-parity)*m*(m+1)**3)
        assert segment == telescope
    assert Q(primitive_numerator(3, -1), 24*3**3) == Q(1,6)
    remainder = (integral_x_times_line((4,-3), Q(1,3), Q(2,3))
                 + integral_x_times_line((5,Q(-9,2)), Q(2,3), Q(1)))
    assert remainder == Q(20,27)
    assert 8*Q(21,32)+4*(remainder+Q(1,3)) == Q(1031,108)
    assert Q(1031,105) < Q(314,100)**2
    print("Exact cost: I_o = pi^2/48 + 20/27; C = 1/12 + 1031/(108*pi^2).")


def integral_cost():
    for m in range(1, 151):
        for floor in (0, 1):
            assert mesh_cost(m, floor) == floor + sum(max(floor, m+2-2*j) for j in range(m-1))
    rational_bound = (Q(1,16)+Q(1,16)+Q(1,96)
                      + integral_x_times_line((4,-3), Q(1,4), Q(2,3))
                      + integral_x_times_line((5,Q(-9,2)), Q(2,3), Q(1)))
    assert rational_bound == Q(1645,1728)
    assert 8*Q(21,32) + 4*(rational_bound+Q(1,3)) == Q(4489,432)
    assert Q(4489,432) < Q(19,18) * Q(314,100)**2
    n, scale = 3000, 10**18
    low_sum = 0
    for m in range(1, n+1):
        lo, hi = Q(1,m+1), Q(1,m)
        lines = [line(lo, lo*mesh_cost(m+1,j), hi, hi*mesh_cost(m,j)) for j in (0,1)]
        a, b = lines[0]
        lines[0] = (a+1, b-Q(1,2))
        cuts = [lo, hi]
        if lines[0][1] != lines[1][1]:
            cross = (lines[1][0]-lines[0][0])/(lines[0][1]-lines[1][1])
            if lo < cross < hi:
                cuts.insert(1,cross)
        value = Q(0)
        for left, right in zip(cuts, cuts[1:]):
            mid = (left+right)/2
            lower_line = min(lines, key=lambda p: p[0]+p[1]*mid)
            value += integral_x_times_line(lower_line, left, right)
        low_sum += (scale*value).__floor__()
    t = Q(1,n+1)
    # For this tail both interpolants dominate 1/(4x) by convexity.
    # The manuscript's upper estimate integrates 1/4 + 2x + 2x^2.
    lower = Q(low_sum,scale) + t/4
    upper = Q(low_sum+n,scale) + t/4+t*t+2*t**3/3
    # Machin's identity and alternating rational arctan bounds.
    def partial(q, stop):
        return sum(Q((-1)**j, (2*j+1)*q**(2*j+1)) for j in range(stop))
    pi_lo = 16*partial(5,12)-4*partial(239,5)
    pi_hi = 16*partial(5,13)-4*partial(239,4)
    cost_lo = (8*Q(21,32)+4*(lower+Q(1,3)))/pi_hi**2
    cost_hi = (8*Q(21,32)+4*(upper+Q(1,3)))/pi_lo**2
    assert cost_hi < Q(10505756,10000000)
    print(f"I_o bracket (approximate endpoints): {float(lower):.12f}, {float(upper):.12f}")
    print(f"C bracket (approximate endpoints): {float(cost_lo):.12f}, {float(cost_hi):.12f}")
    print("Exact tests passed for 1645/1728, 4489/(432*pi^2), and C < 1.0505756.")


def series_and_difference_checks():
    # Independent coefficients of the two expansions in x_n=q^n/(1-q^(2n)).
    limit = 200
    direct_a = [0]*(limit+1)
    direct_b = direct_a[:]
    from_first = direct_a[:]
    from_cubes = direct_a[:]
    for d in range(1, limit+1, 2):
        for n in range(d, limit+1, d):
            direct_a[n] += 1
            direct_b[n] += d*d
    for n in range(1, limit+1):
        powers = range(n, limit+1, 2*n)
        for i in powers:
            from_first[i] += 1
            for j in powers:
                if i+j+n > limit:
                    break
                for k in range(n, limit-i-j+1, 2*n):
                    from_cubes[i+j+k] += 1
    assert direct_a == from_first
    assert direct_b == [a+8*c for a,c in zip(from_first,from_cubes)]
    field = 241
    @cache
    def jet(z, k, r):
        n = 2*k+1
        a = pow(z,n,field)
        inv = pow(1-a,-1,field)
        # Expand 1/(1-a*(1+t)^n) as a finite geometric series in
        # ((1+t)^n-1), whose powers can be expanded by the binomial theorem.
        coefficient = 0
        for j in range(r+1):
            power = sum((-1)**(j-i)*comb(j,i)*comb(n*i,r) for i in range(j+1))
            coefficient += pow(a*inv,j,field)*power
        return (inv*coefficient-int(r==0)) % field
    count = original = 0
    for d in (2,4,6,8,10,12,16,20,24):
        period = d//2
        proper_divisors = [j for j in range(1,d) if d%j==0]
        primitive = [z for z in range(1,field) if pow(z,d,field)==1
                     and all(pow(z,j,field)!=1 for j in proper_divisors)]
        assert len(primitive) == sum(gcd(d,j)==1 for j in range(d))
        for z in primitive:
            for start in range(3*period):
                for r in range(7):
                    length = r+3
                    indices = [start+j*period for j in range(length+1)]
                    signed = [(-1)**(length-j)*comb(length,j)*jet(z,k,r)
                              for j,k in enumerate(indices)]
                    for u,v in ((1,0),(0,1),(-1,1),(-9,1),(3,-2)):
                        value = sum(t*(u+v*(2*k+1)**2) for t,k in zip(signed,indices))
                        assert value % field == 0
                        count += 1
                        original += r < 6
    print(f"Two formal series identities through degree {limit}.")
    print(f"{count} even-root differences passed ({original} through Taylor degree 5).")


if __name__ == "__main__":
    closed_form_check()
    integral_cost()
    series_and_difference_checks()
    determinant_checks()
