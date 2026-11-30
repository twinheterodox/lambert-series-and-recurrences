"""Outward bounds for the limiting frequency of ones in the prime-square sum."""

from fractions import Fraction
from math import ceil, floor, isqrt

import numpy as np


def primes_through(limit):
    sieve = bytearray([1]) * (limit + 1)
    sieve[:2] = bytes(2)
    for prime in range(2, isqrt(limit) + 1):
        if sieve[prime]:
            start = prime * prime
            sieve[start::prime] = bytes((limit - start) // prime + 1)
    return [n for n in range(2, limit + 1) if sieve[n]]


def grid_shifts(period, bits):
    """Nonzero grid increments with their multiplicities."""
    if period <= bits:
        denominator = (1 << period) - 1
        return [(1 << (bits + r)) // denominator for r in range(period)]
    return [1 << j for j in range(bits)]


def certificate():
    bits, prime_cutoff, sieve_limit = 14, 12_000, 500_000
    width, mass, wrap_cells = 1 << bits, 1 << 46, 682
    primes = primes_through(sieve_limit)
    counts = np.zeros(width, dtype=np.int64)
    counts[0] = mass
    tail_units = 0

    for prime in primes:
        period = prime * prime
        if prime > prime_cutoff:
            tail_units += (mass + period - 1) // period
            continue
        shifts = grid_shifts(period, bits)
        # Subtract the zero-shift contributions first. The intermediate
        # correction has absolute value at most bits * mass < 2**63.
        correction = -len(shifts) * counts
        for shift in shifts:
            correction += np.roll(counts, shift)
        counts += correction // period

    assert min(counts) >= 0
    lost_units = mass - sum(map(int, counts))
    first_moment = sum(j * int(c) for j, c in enumerate(counts))
    wrap_units = sum(map(int, counts[-wrap_cells:]))
    # The endpoints alone do not distinguish increasing and decreasing prime order.
    assert (lost_units, first_moment, wrap_units, tail_units) == (
        11_623_950, 443_929_954_002_424_257, 46_017_897_314, 558_038_040
    ), "The grid counts differ from the increasing-prime-order certificate."

    missing = Fraction(lost_units, mass)
    mean = Fraction(first_moment, width * mass)
    tail = Fraction(tail_units, mass) + Fraction(1, sieve_limit)
    error = Fraction(1, 2 * width) + tail
    lower = mean - Fraction(wrap_units, mass) - missing - width * error / wrap_cells
    upper = mean + missing + error

    print(f"Lost mass units:             {lost_units}")
    print(f"Weighted grid count:         {first_moment}")
    print(f"Count in last {wrap_cells} cells:     {wrap_units}")
    print(f"Rounded tail units:          {tail_units}")
    outward = floor(10**6 * lower), ceil(10**6 * upper)
    assert lower <= upper and outward == (383422, 385089)
    print(f"Bounds in millionths:        [{outward[0]}, {outward[1]}]")


if __name__ == "__main__":
    certificate()
