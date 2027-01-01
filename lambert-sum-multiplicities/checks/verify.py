"""Finite checks for How many copies are needed for a rational Lambert sum?"""

from bisect import bisect_right
from collections import Counter
from fractions import Fraction
from itertools import product
from math import gcd, lcm, prod


def arithmetic(bound):
    """All positive divisors and the inverse of summation on divisors."""
    divisors = [[] for _ in range(bound + 1)]
    for d in range(1, bound + 1):
        for multiple in range(d, bound + 1, d):
            divisors[multiple].append(d)
    mu = [0] * (bound + 1)
    mu[1] = 1
    for n in range(2, bound + 1):
        mu[n] = -sum(mu[d] for d in divisors[n][:-1])
    return divisors, mu


def opening():
    for b in range(2, 1001):
        r = Fraction(1, b)
        for i, count in enumerate((0, b - 1, b - 1, 0), 1):
            w = Fraction(1, b**i - 1)
            assert min(b - 1, r // w) == count
            r -= count * w
        assert r == Fraction(1, b * (b + 1) * (b*b + b + 1))
    dots = [[d for d in range(2, 9) if n % d == 0] for n in range(9, 17)]
    assert dots == [[3], [2, 5], [], [2, 3, 4, 6], [], [2, 7], [3, 5], [2, 4, 8]]
    print("Opening remainders for bases 2 through 1000 and all 56 diagram cells agree.")


def gap_estimate(limit, b=7, length=36):
    """Certify the complete, infinite error bound for finitely many cuts."""
    div, _ = arithmetic(2 * limit + length)
    primes = [p for p in range(2, 2 * limit) if len(div[p]) == 2]
    scale = b**length
    error = {}
    for p in primes:
        # Scale the bound 1/(b^2-1) + (b-1) sum_{i>=2} tau(p-1+i) b^(-i).
        # Beyond 'length' replace tau(t) by t. The remaining scaled sum
        # is p+length+1/(b-1). Round both upper bounds outwards.
        value = scale // (b*b - 1) + 1
        value += (b - 1) * sum(len(div[p-1+i]) * b**(length-i)
                               for i in range(2, length + 1))
        error[p] = value + p + length + 1
    worst = (0, 0, 0)
    for n in range(2, limit + 1):
        j = bisect_right(primes, n)
        while j < len(primes) and primes[j] < 2*n and error[primes[j]] >= scale:
            j += 1
        assert j < len(primes)
        p = primes[j]
        assert n < p < 2*n and error[p] < scale
        worst = max(worst, (error[p], n, p))
    print(f"Prime cuts for n=2,...,{limit} at b={b}: {limit-1} passed.")
    print("Largest certified upper bound among the chosen cuts:",
          Fraction(worst[0], scale), "at n =", worst[1], "p =", worst[2])


def grids():
    """Run the actual greedy choices on both complete finite lists of targets."""
    total = [0, 0]
    gaps = 0
    for b, m in product(range(2, 11), range(1, 5)):
        s = m + 1
        base = b**s
        for fine in (0, 1):
            y = 2*s - 1 + fine
            # All choices before s are zero. Clear all denominators exactly.
            grid = b**y
            scale = lcm(grid, *(b**j - 1 for j in range(s, y+1)))
            step = scale // grid
            weights = [scale // (b**j - 1) for j in range(s, y+1)]
            first_tail_bound = Fraction(1, base) + Fraction(1, base*base*b)
            missed = []
            targets = b**(y-m)
            for numerator in range(1, targets+1):
                r = numerator * step
                prefix = 0
                for index, weight in enumerate(weights):
                    taken = min(b-1, r // weight)
                    r -= taken * weight
                    prefix = b*prefix + taken
                    if index == 0 and r*first_tail_bound.denominator > (
                            scale * first_tail_bound.numerator):
                        # More than the upper bound for L_s remains.
                        assert taken < b-1 and r < weight
                        missed.append(numerator)
                        break
                else:
                    # Positive and below L_y, since L_y > 1/b^y.
                    assert 0 < r <= step
                    assert numerator == prefix + 1 + fine*(prefix//base)
            expected = [k*(base+1) for k in range(1, b)] if fine else []
            assert missed == expected
            total[fine] += targets
            gaps += len(missed)
    print("Grid targets through the denominator exponent:", total[0], "coarse,",
          total[1], "fine.")
    print("Exact first-step gaps on the finer grids:", gaps)


def block_grid(b, m, y, exhaustive):
    """Check Appendix A from the exact prefix values, in units of b^(-y)."""
    s, r = m + 1, y // 2
    assert b >= 7 and 2*s-1 <= y <= 3*s-2
    grid, length = b**y, b**(y-r)
    size = grid // b**m
    scale = lcm(*(b**j-1 for j in range(s, y+1)))
    weights = [scale * grid // (b**j-1) for j in range(s, y+1)]
    high = r-s+1
    # For each high prefix check all low prefixes, or enclose them by
    # monotonicity. After removing first occurrences, each weight is positive.
    extra = [w - scale*b**(y-j) for j, w in enumerate(weights, s)]
    assert min(extra) > 0
    max_low = (b-1) * sum(extra[high:])
    bound = weights[-1]  # The unused tail is strictly less than w_y.
    last = 0
    omitted = 0
    for h, digits in enumerate(product(range(b), repeat=high)):
        shift = 0
        for a in digits:
            shift = b*b*shift + a
        shift *= b**(y % 2)
        # The least and greatest excess in this block give bounds for
        # every prefix, including the ones past the final grid endpoint.
        min_extra = sum(w*a for w, a in zip(extra, digits))
        assert min_extra >= shift*scale
        assert h == 0 or min_extra > shift*scale
        assert min_extra + max_low + bound < (shift+2)*scale
        first = h*length + shift + 1
        assert last < first <= size
        omitted += first - last - 1
        last = first + length - 1
        if exhaustive:
            # Directly enumerate the actual sums in digit order. A positive
            # prefix cannot be integral, and L_y lies between b^(-y) and w_y.
            start = sum(w*a for w, a in zip(weights, digits))
            def all_sums(index, subtotal):
                if index == len(weights) - 1:
                    for a in range(b):
                        yield subtotal + a*weights[index]
                else:
                    for a in range(b):
                        yield from all_sums(index+1, subtotal + a*weights[index])
            for k, value in enumerate(all_sums(high, start)):
                n = first + k
                assert value == 0 or (n-1)*scale < value
                assert 0 < n*scale - value <= scale
                assert value + bound < (n+1)*scale
            assert k + 1 == length
    assert omitted == last-size == (b-1)*sum(b**(y-2*d) for d in range(s, r+1))
    return size, omitted, size // length


def further_grids():
    cases = [(b, 2, 7) for b in (7, 8, 9, 10, 11, 13)]
    cases += [(b, 3, y) for b in (7, 8) for y in (9, 10)]
    full = [block_grid(b, m, y, True) for b, m, y in cases]
    assert sum(n for n, _, _ in full) == 4041456
    assert sum(missing for _, missing, _ in full) == 1379
    print("Appendix A, ten exhaustive grids: 4041456 prefixes, 1379 omissions.")
    # Test more high digits and both parities at the last permitted cut.
    blocks = 0
    grids = 0
    for b, m in product((7, 8, 10), range(1, 10)):
        for y in range(2*m+1, 3*m+2):
            _, _, count = block_grid(b, m, y, False)
            grids += 1
            blocks += count
    print("Appendix A, endpoint bounds:", blocks, "blocks across", grids, "grids.")


def congruences():
    """Exact local tests plus complete small examples in the two residue classes."""
    cases = 0
    for q, a, k in product((101, 103, 107, 109, 113, 127, 131, 137),
                            range(1, 4), (1, 2)):
        power = q**a
        mod = q * power
        z = 2 * pow(3, -1, mod) % mod
        h = (power - 1) * pow(z, -k, mod) % mod
        for u, j in product((1, 2), range(1, 131)):
            if j == 1 and k == u:
                assert gcd(h * z**u + j, mod) == power
            else:
                num = (Fraction(j) - Fraction(2, 3)**(u-k)).numerator
                assert num**2 % gcd(h * z**u + j, mod) == 0
            assert (j * 3**u + 2**u)**2 % gcd(z**u + j, mod) == 0
            assert (j * 2**k - 3**k)**2 % gcd(h + j, mod) == 0
            assert (j + 1)**2 % gcd(1 + j, mod) == 0
            cases += 1
    print("Local active and inactive residue tests:", cases)

    # Test the congruence algebra on residue representatives. They do
    # not have to be prime. The four auxiliary primes are disjoint.
    def crt(components):
        M = prod(mod for _, mod in components)
        return sum(a * (M // mod) * pow(M // mod, -1, mod)
                   for a, mod in components) % M

    small, _ = arithmetic(100)
    primes = [p for p in range(2, 101) if len(small[p]) == 2]
    products = [(101, 103), (107, 109)]
    complete = 0
    for c, D in product(range(1, 49), (1, 2**10 * 3**3 * 17)):
        base = []
        for q in primes:
            mod = q
            while mod <= 2*lcm(2, c) or D % (mod*q) == 0:
                mod *= q
            base.append((q, mod))
        h_data = [(c-1 if c % q == 0 else 1, mod) for q, mod in base]
        for k, packet in enumerate(products, 1):
            for q in packet:
                z = 2 * pow(3, -1, q*q) % (q*q)
                h_data.append(((q-1)*pow(z, -k, q*q), q*q))
        h = crt(h_data)
        W = prod(mod for _, mod in h_data)
        assert gcd(h, W) == 1 and h > 100
        for i in (1, 2):
            p_data = [(1, mod) for _, mod in base] + [(1, h)]
            for k, packet in enumerate(products, 1):
                for q in packet:
                    z = 2 * pow(3, -1, q*q) % (q*q)
                    p_data.append((z if i == k else 1, q*q))
            p = crt(p_data)
            assert (p - 1) % D == 0 and W % D == 0
            assert gcd(p, W*h) == 1
            target = [2, 2, lcm(2, c), lcm(2, c)]
            target[i+1] *= prod(products[i-1])
            for x, part in zip([p, p*p, h*p, h*p*p], target):
                assert gcd(x + 1, W*h) == part
                assert gcd((x + 1)//part, W*h) == 1
            complete += 1
    print("Complete CRT rows with exact prescribed parts:", complete)


def cancellation(div):
    primes = [p for p in range(2, 32) if len(div[p]) == 2]
    count = 0
    for h, p in product(primes, repeat=2):
        if h == p:
            continue
        row = Counter()
        for x, sign in [(h*p*p, 1), (h*p, -1), (p*p, -1), (p, 1)]:
            for d in div[x]:
                row[d] += sign
        assert {d: v for d, v in row.items() if v} == {h*p*p: 1}
        count += 1
    print("Four-place identities on distinct ordered pairs of primes:", count)


def limiting_rule(m, end, div, mu):
    """Evaluate the sign recurrence backwards from prime endpoints."""
    u = [0] * (2 * end + 5)

    def earlier(j):
        return sum(mu[j//d] * sum(u[g] for g in div[d+1] if g > m and g != j+1)
                   for d in div[j] if d > m)

    i = m + 1
    while i <= end + 1:
        p = i
        while len(div[p]) != 2:
            p += 1
        assert p == i or p <= 2*i - 2
        u[p] = 1
        for j in range(p-1, i-1, -1):
            assert j//2 + 1 < i
            u[j] = int(u[j+1] + earlier(j) > 0)
        i = p + 1
    assert u[m+1] == 1
    sums = [sum(u[d] for d in div[n]) for n in range(end + 2)]
    assert min(sums[m+1:]) > 0
    v = [sum(mu[n//d]*sums[d+1] for d in div[n] if d > m)
         for n in range(end + 1)]
    assert all(u[n] == int(v[n] > 0) for n in range(m+1, end+1))
    return u, v


def greedy(m, b, end):
    """Outward intervals in units b^(-end-25) for the actual reciprocals."""
    scale = b**(end + 25)
    lo = hi = scale // b**m
    out = [0] * (m + 1)
    power = b**m
    for _ in range(m+1, end+1):
        power *= b
        w = scale // (power - 1)
        a = min(b - 1, lo // (w+1))
        assert a == min(b - 1, hi // w) and a >= 0
        out.append(a)
        lo -= a * (w+1)
        hi -= a * w
        assert 0 < lo <= hi < scale // power
    return out


def compare(div, mu, end):
    decisions = 0
    for m in (1, 2, 3, 4, 5, 8, 13, 32, 101):
        u, v = limiting_rule(m, end, div, mu)
        if m == 1:
            assert [(u[j], v[j]) for j in range(2, 11)] == [
                (1, 1), (1, 1), (0, 0), (1, 2), (0, -1),
                (1, 2), (1, 1), (1, 1), (0, -2)]
            assert (u[17], v[17]) == (1, 3)
        for b in (97, 128, 211, 257, 512):
            actual = greedy(m, b, end)
            assert all(actual[n] == b*u[n] - v[n] for n in range(m+1, end+1))
            decisions += end - m
    print("Digit comparisons with certified greedy choices:", decisions)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without optimization so that assertions are enabled.")
    opening()
    grids()
    further_grids()
    gap_estimate(16000)
    congruences()
    divisors, mobius = arithmetic(32000)
    cancellation(divisors)
    compare(divisors, mobius, 1200)
