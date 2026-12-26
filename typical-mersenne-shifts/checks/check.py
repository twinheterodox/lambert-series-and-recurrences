"""Exact finite checks for Rational subsums for a typical Mersenne shift."""

from fractions import Fraction as F
from math import factorial


def require(test, *details):
    if not test:
        raise ArithmeticError(details)


def derivative(n, b, t, j):
    return F(factorial(j), 2**n) / b**(j*n) / (1-t/b**n)**(j+1)


def check_geometry():
    count = 0
    for b in map(F, [F(3, 2), 2, 3]):
        for t in (b/7, b/2, 6*b/7):
            for j in range(4):
                rate = 2*b**j
                weights = [None] + [derivative(n, b, t, j) for n in range(1, 61)]
                # Beyond 60 each ratio is less than 1/rate.
                tail = F(0)
                bound = weights[60]/(rate-1)
                for n in range(60, 0, -1):
                    if n <= 18:
                        lower = weights[n]-tail-bound
                        upper = weights[n]-tail
                        require(0 < lower < upper, b, t, j, n)
                        if j == 0:
                            # Sum the independent series for G_n through power 40.
                            ratio = t/b**n
                            partial = sum((ratio**i * (1-1/(2*b**i-1))
                                           for i in range(1, 41)), F(0)) / 2**n
                            error = ratio**41 / ((1-ratio)*2**n)
                            require(max(lower, partial) < min(upper, partial+error),
                                    b, t, n, "gap enclosures")
                        else:
                            require(lower >= weights[n]*(1-1/(rate-1)),
                                    b, t, j, n, "derivative gap")
                        count += 1
                    tail += weights[n]
    # For the example at the second digit, t = 9/8 puts 1/3 in the gap.
    t = F(9, 8)
    later = sum((1/(2**n-t) for n in range(3, 13)), F(0))
    require(later+F(1, 2**11) < F(1, 3) < 1/(4-t))
    print("Gap enclosures and strict separations:", count)
    print("The second-digit gap at t = 9/8 contains 1/3.")


def sign_at(m, bits, digit, k, h, terminating):
    """Sign of W_z(t/2^m)-1, evaluated at t=digit/2^bits."""
    n = m+k
    a = (1 << n)-h
    prefix = a if terminating else a-1
    power = bits+m+32
    unit = 1 << power
    denom = 1 << (bits+m)
    # Floor each rescaled weight. Include the nonterminating ones to power.
    total = 0
    for i in range(1, n+1 if terminating else power+1):
        if i > n or (prefix >> (n-i)) & 1:
            total += (unit*denom)//((denom << i)-digit)
    # Each floor costs less than one unit. The remaining tail costs at most two.
    if total > unit:
        return 1
    if total+power+2 < unit:
        return -1
    raise ArithmeticError(("undecided endpoint", m, k, h, terminating, digit))


def bracket(m, k, h, terminating):
    bits = 3*m+2*k+12
    unit = 1 << bits
    lo, hi = 0, 2*unit
    require(sign_at(m, bits, lo, k, h, terminating) == -1)
    require(sign_at(m, bits, hi, k, h, terminating) == 1)
    while hi-lo > 1:
        mid = (hi+lo)//2
        if sign_at(m, bits, mid, k, h, terminating) < 0:
            lo = mid
        else:
            hi = mid
    return F(lo, unit), F(hi, unit)


def check_intervals():
    printed = {
        10: (14990592100, 14990599239),
        11: (14995293813, 14995295599),
        12: (14997646346, 14997646793),
    }
    count = 0
    for m in (10, 18, 26):
        family = []
        for j in range(3):
            level = m+j
            eps = F(1, 2**level)
            for k in range(1, 7):
                for h in range(1, 2**k, 2):
                    v = F(3*h, 2**k)
                    if v > 2:
                        continue
                    left = bracket(level, k, h, True)
                    right = bracket(level, k, h, False)
                    require(left[1] < right[0], level, k, h)
                    centre = v-F(3, 7)*v**2*eps
                    for end in (*left, *right):
                        require(abs(end-centre) < 32*eps**2, level, k, h, end)
                    predicted = 2*v*eps**2/4**k
                    for size in (right[0]-left[1], right[1]-left[0]):
                        require(abs(size/predicted-1) < 32*eps, level, k, h)
                    if k == h == 1 and level in printed:
                        for bounds, value in zip((left, right), printed[level]):
                            require(all(x * 10**10 // 1 == value for x in bounds),
                                    level, bounds, value)
                        print(f"Table row m = {level} verified at 10 decimal places.")
                    family.append((left[0], right[1]))
                    count += 1
        family.sort()
        for first, second in zip(family, family[1:]):
            require(first[1] < second[0], m, first, second)
        print(f"Disjoint failure intervals for m = {m}, {m+1}, {m+2}: {len(family)}")
    print("Endpoint roots enclosed:", 2*count)


def check_series():
    total = F(0)
    for k in range(1, 17):
        odds = [h for h in range(1, 2**k, 2) if 3*h < 2**(k+1)]
        number = (2**k-(-1)**k)//3
        require(len(odds) == number and sum(odds) == number**2, k)
        total += F(3*sum(odds), 8**k)
        expanded = sum((F(1, 2)**i - 2*F(-1, 4)**i + F(1, 8)**i)
                       for i in range(1, k+1)) / 3
        require(total == expanded, k)

    def geometric(r):
        return r/(1-r)

    a = (geometric(F(1, 2))-2*geometric(F(-1, 4))+geometric(F(1, 8)))/3
    b = a/(1-F(1, 4))
    require(a == F(18, 35) and b == F(24, 35))
    # At k = h = 1 the limiting centre is 3/2. The shift range has length 2.
    share = (2*F(3, 2)/4)/2/a
    require(share == F(35, 48))
    require(a/b == F(3, 4) and (a/b)/(1-F(1, 4)) == 1)
    print("Odd label counts and partial sums through k = 16 agree.")
    print("Single and tail probability constants:", a, b)
    print("Limiting conditional mass at 3/2:", share)
    print("Limiting probability of first failure at offset zero:", a/b)


if __name__ == "__main__":
    check_geometry()
    check_intervals()
    check_series()
