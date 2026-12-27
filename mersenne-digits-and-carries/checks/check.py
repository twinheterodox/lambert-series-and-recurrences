"""Finite examples from Binary digits and integer carries in Mersenne subsums."""
from fractions import Fraction as Q
from itertools import product
from math import gcd


def binary_carries():
    checks = 0
    for flags in product((0, 1), repeat=7):
        selected = [d for d, keep in enumerate(flags, 1) if keep]
        x = sum((Q(1, 2**d - 1) for d in selected), Q())
        incoming = x // 1
        for n in range(1, 33):
            count = sum(n % d == 0 for d in selected)
            # Sum the future occurrences of each exponent geometrically.
            tail = sum((Q(2**(n % d), 2**d - 1) for d in selected), Q())
            digit = (2**n * x // 1) % 2
            assert count + tail // 1 == 2*incoming + digit
            if selected == [3, 4] and n == 12:
                assert (count, incoming, tail // 1, digit) == (2, 1, 0, 0)
            incoming = tail // 1
            checks += 1
    return checks


def moving_targets():
    checks = 0
    for length in range(2, 17):
        target = 1 - Q(1, 2**length - 1)
        for m in range(length):
            phase = (2**m * target) % 1
            margin = Q(1, 2**(length + 1))
            assert min(phase, 1 - phase, abs(phase - Q(1, 2))) >= margin
            assert (phase >= Q(1, 2)) == (m != length - 1)
            checks += 1
    return checks


def even_blocks():
    checks = 0
    for n in range(4, 66, 2):
        actual = sum(Q(1, 2**d - 1) for d in range(n+2, 2*n+1, 2))
        ideal = Q(1, 3*2**n)
        assert 0 < ideal - actual < Q(1, 3*2**(2*n))
        total = Q()
        for m in range(n+1, 2*n+1):
            shifted = 2**m * actual % 1
            distance = min(shifted, 1-shifted)
            assert abs(distance - Q(1, 3)) <= 2**m * (ideal - actual)
            total += distance
            checks += 1
        assert abs(total - Q(n, 3)) < Q(2, 3)
    return checks


def reversals():
    checks = 0
    for g, a, b in product(range(1, 4), repeat=3):
        common = (1 << g) - 1
        groups = [((1 << a) - 1) << g, ((1 << b) - 1) << (g + a)]
        size = 1 << (g + a + b)
        selected = {s for s in range(size) if s.bit_count() % 2}
        for group in groups:
            for s in range(size):
                if s & group and s & common and not s & ~(group | common):
                    selected.symmetric_difference_update({s})
        for v in range(size):
            count = sum((s & v) == s for s in selected)
            extra = sum(bool(v & group) for group in groups) if v & common else 0
            assert count == (1 << v.bit_count()) // 2 + extra
            checks += 1
    return checks


def margin():
    checks = 0
    for p in range(1, 11):
        for c in range(2**p - 1):
            delta = Q(c, 2**p - 1)
            for j in range(1, p + 1):
                error = -2**(p-j) * delta + Q(c + 1, 2**j)
                assert error % 1 == (1-delta) / 2**j
                checks += 1
    return checks


def widths():
    checks = 0
    for d in (6, 12, 18, 24):
        # Include centers outside the unit interval.
        for h in (lambda z: z % 5, lambda z: 5 if z % 2 else 1):
            for m in range(d):
                for v in (Q(1, 3), Q(3, 4)):
                    x = (m + v) / d
                    centers = {Q(n, d) for n in range(m-5, m+6)
                               if 1 - h(gcd(n, d)) <= n-m <= h(gcd(n, d))}
                    reduced = {Q(a, q) for q in range(1, d+1) if d % q == 0
                               for a in range(-5, q+6) if gcd(a, q) == 1
                               and abs(x - Q(a, q)) < Q(h(d//q), d)}
                    assert centers == reduced
                    checks += 1
    return checks


def carries():
    checks = 0
    for coeffs in product((-1, 0, 1), repeat=4):
        t = [sum(c for d, c in zip((1, 2, 3, 6), coeffs) if n % d == 0)
             for n in range(6)]
        for b in (2, 3, 6):
            q = b**6 - 1
            carry = [sum(b**(6-j)*t[(n+j) % 6] for j in range(1, 7)) for n in range(6)]
            for n in range(6):
                assert carry[n] == b*carry[n-1] - q*t[n]
                assert (carry[n] + q*sum(b**i*t[(n-i) % 6] for i in range(13))) % b**13 == 0
                checks += 1
    return checks


if __name__ == "__main__":
    print("Ordinary binary carries:", binary_carries())
    print("Pool divisibility patterns:", reversals())
    print("One-sided errors:", margin())
    print("Changing targets near one:", moving_targets())
    print("Shifts of even blocks:", even_blocks())
    print("Reduced-fraction counts:", widths())
    print("Periodic carries, forward and backward:", carries())
