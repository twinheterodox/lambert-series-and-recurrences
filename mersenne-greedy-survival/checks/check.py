"""Check the certificate, the two runs and the interval recursion. Standard library only."""
from collections import Counter
from fractions import Fraction as F
from functools import cache
from math import ceil, gcd, isqrt, lcm, prod
from pathlib import Path

if not __debug__:
    raise SystemExit("Run without -O. Assertions are part of the verification.")


def trial_prime(p):
    return p >= 2 and all(p % d for d in range(2, isqrt(p) + 1))


def check_certificate():
    lines = iter(Path(__file__).with_name("certificate.txt").read_text("ascii").splitlines())
    primes = {p for p in range(2, 1000) if trial_prime(p)}
    m, period = 32, 100003
    assert trial_prime(period)
    ones, zeros = {period}, set(range(1, m))   # indices of the word start at one
    n = m + 1
    witnesses = rows = factorizations = forced = 0
    for line in lines:
        kind, *fields = line.split()
        if kind == "p":
            p, base, *factors = map(int, fields)
            assert p >= 1000 and p not in primes and set(factors) <= primes
            assert prod(factors) == p - 1
            assert pow(base, p - 1, p) == 1
            for q in set(factors):
                assert pow(base, (p - 1) // q, p) != 1
            primes.add(p)
            witnesses += 1
            continue
        assert kind == "y"
        y, k, length = map(int, fields)
        assert n <= y < 2*n and 1 <= k <= length
        # Every as-yet uncovered n through y now has n <= y < 2*n.
        n = y + 1
        if rows < 4:
            assert (y, k) == [(54, 1), (108, 1), (216, 2), (420, 3)][rows]
        rows += 1
        forced += k
        # Position y+j after the binary point is entry y+j-1 of the repeated word.
        ones.update(1 + (y+j-2) % period for j in range(1, k+1))
        total = 0
        for j in range(1, length+1):
            factors = list(map(int, next(lines).split()))
            assert set(factors) <= primes and prod(factors) == y+j
            # Enumerate the divisors themselves, with no multiplicities.
            divisors = {1}
            for p in factors:
                divisors |= {p*d for d in divisors}
            assert len(divisors) == prod(e+1 for e in Counter(factors).values())
            count = sum(m < d < y+j for d in divisors)
            total += count << (length-j)
            factorizations += 1
        tail = 2*(isqrt(y+length) + 3)
        assert total + tail <= (1 << length) - (1 << (length-k))
    assert rows == 58 and n-1 == 1355712646745076480 > 2**60
    assert factorizations == 1353 and witnesses == 2627
    assert forced == 222 and len(ones) == forced + 1
    assert not (zeros & ones)
    free = period - len(zeros | ones)
    assert free == 99749
    print(f"{rows} intervals cover first failures 33 through {n-1}")
    print(f"{factorizations} factorizations, {witnesses} full-order witnesses")
    print(f"{forced} required ones before folding into the word")
    print(f"period {period}: {len(zeros)} zeros, {len(ones)} ones, {free} free")


def check_run():
    # Check the entire run, even after changing up to two of seven low bits of j.
    depth, center = 256, 259
    denoms = [2*(2**16+s) for s in (-1, 1)]
    assert all(gcd(center, b) == 1 for b in denoms)
    centers = {2*((center//2) ^ mask) + 1 for mask in range(128)
               if mask.bit_count() <= 2}
    numerators = {a + 2*h for a in centers for h in range(-16, 17)}
    assert len(centers) == 29 and len(numerators) == 130
    assert set(range(227, 292, 2)) <= numerators
    assert all(a > 0 and a % 2 for a in numerators)
    scale = lcm(*denoms, *(2**i-1 for i in range(1, depth+1)))
    weights = [scale//(2**i-1) for i in range(1, depth+1)]
    def verify(numerators, prefix):
        for b in denoms:
            for a in sorted(numerators):
                r = a*(scale//b)
                for i, weight in enumerate(weights, 1):
                    take = r >= weight
                    if i <= len(prefix):
                        assert take == prefix[i-1]
                    if take:
                        r -= weight
                    # An exact lower bound on the available tail suffices.
                    assert 0 <= r << i <= scale

    verify(numerators, ())
    print(f"{len(centers)} centers, {len(numerators)} numerators, {len(denoms)} signs, {depth} steps")

    # The prefix 101 fixes P = 1 + 1/7. The whole cell [38/32,39/32)
    # lies inside [P+T/8,P+7T/8], T = 1/8. Here U = 2^16 and c = 1.
    U = 1 << 16
    P, T = 1+F(1, 7), F(1, 8)
    assert P+T/8 <= F(38, 32) < F(39, 32) <= P+7*T/8
    centers = {2*(38*(U//32)+s)+1 for s in range(128)}
    assert centers == {155649 + 2*s for s in range(128)}
    assert gcd(155649, denoms[0]) == 3
    assert all(gcd(155651, b) == 1 for b in denoms)
    numerators = {a + 2*h for a in centers for h in range(-16, 17)}
    assert numerators == set(range(155617, 155936, 2))
    verify(numerators, (1, 0, 1))
    print(f"prefix 101: {len(centers)} centers, {len(numerators)} numerators, "
          f"{len(denoms)} signs, {depth} steps")


def check_placement():
    # One short interval for each prescribed prefix. The extreme J and h
    # suffice by monotonicity. This is a check of the initial placement only.
    U = 2**16
    prefixes = [F(0)]
    count = tested = 0
    for m in range(1, 9):
        T = F(1, 2**m)
        prefixes += [P + F(1, 2**m-1) for P in prefixes]
        assert len(set(prefixes)) == 2**m
        for P in prefixes:
            unit = T/4
            i = ceil((P+T/8)/unit)
            if (i+1)*unit == 1:
                i += 1
            left, right = i*unit, (i+1)*unit
            assert P+T/8 <= left < right <= P+7*T/8
            lo, hi = int(U*left), int(U*right)-1
            assert lo >> (16-m-2) == hi >> (16-m-2) == i
            count += 1
            for J in (lo, hi):
                c, j = divmod(J, U)
                assert c in (0, 1) and j != U-1
                for sign in (-1, 1):
                    b = U+sign
                    z = F(j, b) if sign == -1 else F(j+1, b)
                    for h in (-16, 16):
                        theta = (h-sign*(c+F(1, 2)))/b
                        x = F(2*J+1+2*h, 2*b)
                        assert x == c+z+theta and P <= x < P+T
                        tested += 1
    assert (count, tested) == (510, 4080)
    print(f"{count} prefixes through length 8, {tested} endpoint and phase checks")


def test_intervals():
    # Manufacture points in first gaps. Earlier choices are known independently.
    # At a small scale keep all numbers as exact integers over a common denominator.
    m, L, N = 100, 28, 520
    X = 2*N
    scale = lcm(1 << (2*N+L+2), *(2**i-1 for i in range(1, N+1)))
    weights = [0] + [scale//(2**i-1) for i in range(1, N+1)]
    counts = Counter()
    for n in (101, 149, 223, 310, 410, 519):
        y = (13*n)//10
        for seed in range(16):
            f = [int((i*i + seed*i + 3*seed) % 17 < 8) for i in range(n)]
            f.append(1)
            if n > m+1:
                f[m+1] = 0
            prefix = sum(weights[i]*f[i] for i in range(1, m+1))
            # Above T_n and below w_n since n >= 2. End the overshooting word at n.
            residual = (scale >> n) + (scale >> (2*n+1))
            # For u=2^n, the terms of T_n after 1/u sum to at most
            # 1/(3*u*(u-1)), bounding 1/(2^d-1) by 1/3 for d >= 2.
            u = 1 << n
            assert (residual*u-scale)*3*(u-1) > scale
            assert residual < weights[n]
            x = sum(weights[i]*f[i] for i in range(1, n)) + residual
            assert 0 < x-prefix < scale >> m

            @cache
            def answer(v, b):
                Z = ((x << (v-1+L)) // scale % (1 << L)) * (scale >> L)
                Z -= prefix << (v-1)
                radius = (8*X*scale) >> b
                for j in range(b+1):
                    for d in range(2, (v+j)//(m+1)+1):
                        w, rem = divmod(v+j, d)
                        if rem:
                            continue
                        bit = answer(w, b-j)
                        if bit is None:
                            radius += scale >> (1+j)
                        elif bit:
                            Z -= scale >> (1+j)
                half, r = divmod(Z, scale//2)
                if min(r, scale//2-r) <= radius:
                    counts["uncertain"] += 1
                    return None
                bit = half % 2
                assert bit == (f[v] if v <= n else 0)
                counts["definite"] += 1
                return bit

            assert answer(y, L) is None
            counts["gaps"] += 1
    print(f"{counts['gaps']} planted gaps detected, {counts['definite']} definite and "
          f"{counts['uncertain']} uncertain states")


if __name__ == "__main__":
    check_certificate()
    check_run()
    check_placement()
    test_intervals()
    print("All checks passed.")
