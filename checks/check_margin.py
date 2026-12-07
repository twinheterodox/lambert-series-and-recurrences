"""A small rational certificate for the sign of the conductor-three norm bound.

Integrate the piecewise linear weights of Krisman, Lemmas 7.1–7.5.
Only sixteen intervals near zero are needed to decide the sign.
"""

from fractions import Fraction as F


def integral(left, right):
    """Integrate x times the affine interpolant of two (x, y) points."""
    x, u = left
    y, v = right
    return (y-x) * ((2*x+y)*u + (x+2*y)*v) / 6


def lattice_weight(m, initial):
    return F(sum(max(0, initial - 2*j) for j in range(m)), m)


def bounds():
    last = 19
    a = [(F(1,m), lattice_weight(m, m+1)) for m in range(last, 2, -1)]
    b = [(F(1,m), lattice_weight(m, m-2)) for m in range(last, 2, -1)]
    a += [(F(3,7), F(2)), (F(1,2), F(11,6)), (F(3,4), F(7,4)),
          (F(1), F(4,3)), (F(3), F(0))]
    b += [(F(1,2), F(0)), (F(1), F(0))]
    ia = sum(integral(x,y) for x,y in zip(a,a[1:]))
    ib = sum(integral(x,y) for x,y in zip(b,b[1:]))
    # For m >= last and 1/(m+1) <= x <= 1/m, the endpoint bounds
    # for the affine weights give x*w_A <= (1+3/m)^2/4, x*w_B <= 1/4.
    ia += (1 + F(3,last))**2 / (4*last)
    ib += F(1,4*last)
    ratio = F(7,8)
    pi_lower = F(314,100)
    cost = (ratio**3 * (F(9,2)*ia + F(27,2)*ib) + F(9,4)*(2-ratio)**3) / pi_lower**2
    budget = F(1,4) + F(3,2)*ratio**2
    return cost, budget-cost


if __name__ == "__main__":
    cost, margin = bounds()
    assert cost < F(27,20) and margin > F(1,20)
    print(f"C(7/8) < {cost} < 1.35")
    print(f"1/4 + (3/2)(7/8)^2 − C(7/8) > {margin} > 0.05")
