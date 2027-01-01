"""Finite illustrations of the proof. Run with python3 -IB verify.py."""

from collections import defaultdict
from fractions import Fraction
from functools import cache
from itertools import product
from math import comb, gcd, lcm, prod, isqrt


def primes(n):
    return tuple(d for d in range(2, n + 1) if all(d % p for p in range(2, isqrt(d) + 1)))


def val(n, p):
    assert n > 0
    e = 0
    while n % p == 0:
        n //= p
        e += 1
    return e


@cache
def divisors(n):
    return tuple(i for i in range(1, n + 1) if n % i == 0)


def tails():
    # The common denominator b^60-1 permits summing every complete period.
    depth = 6
    L = lcm(*range(1, depth + 1))
    counter = 0
    strict = 0
    for b in (2, 3, 5, 10):
        den = b**L - 1
        prices = [0] + [den // (b**d - 1) for d in range(1, depth + 1)]
        for row in product(range(3), repeat=depth):
            f = (0,) + row
            S = sum(m * w for m, w in zip(f, prices))
            F = [sum(f[d] for d in range(1, depth + 1) if n % d == 0)
                 for n in range(1, L + 1)]
            reading = sum(F[j] * b**(L-1-j) for j in range(L))
            assert reading == S
            Q = den // gcd(den, S)
            phases = {}
            for y in range(2 * L):
                direct = sum(f[d] * b**(y % d) * prices[d] for d in range(1, depth + 1))
                assert direct == reading >= S
                if y > 0 and any(f[y + 1:]):
                    assert (reading - S) * Q >= den
                    strict += 1
                residue = pow(b, y, Q)
                assert (reading - phases.setdefault(residue, reading)) % den == 0
                reading = b * reading - den * F[y % L]
                counter += 1
    print(f"Rescaled tails and phases: {counter:,} readings, {strict:,} strict comparisons")


@cache
def U(j):
    return j * (j + 1) * (j + 2)**(3 + 1 + isqrt(3*j - 1))


def make_pair(a, J, H, D, factors, extra_primes):
    # 'factors' specifies v. 'extra_primes' accounts for primes of aD above 4H.
    v = prod(p**e for p, e in factors.items())
    P = sorted(set(primes(4*H)) | set(factors) | set(extra_primes))
    assert gcd(a*D, v) == 1 and min(factors) > 4*H
    s = sp = 0
    W = 1
    for p in P:
        if a % p == 0:
            e = val(a, p)
            q = p**e
            r = next(i for i in range(2*q) if val(i + J, p) == e)
            rp = r
        elif p in factors:
            r, rp = p**factors[p] - J, 0
        else:
            r = rp = int(J % p == 0)
        height = max(val(D, p), 1 + max(val(i + j, p) for i in (r, rp)
                                        for j in range(1, H + 1)))
        modulus = p**height
        inv = pow(W, -1, modulus)
        s += W * (((r - s) * inv) % modulus)
        sp += W * (((rp - sp) * inv) % modulus)
        W *= modulus
    assert W % D == 0 and (s - sp) % D == 0 and W % (a*v) == 0
    assert all(gcd((i+j) // gcd(i+j, W), W) == 1
               for i in (s, sp) for j in range(1, H+1))
    return s, sp, W, v


def progressions():
    s, sp, W, _ = make_pair(12, 5, 5, 6, {29: 1}, ())
    rows = [[gcd(i+j, W) for j in range(1, 6)] for i in (s, sp)]
    assert rows == [[8, 3, 2, 5, 348], [8, 3, 2, 5, 12]]
    print("Fixed parts at depths 1 to 5:", *rows)
    pairs = early = late = 0
    for a, H, D, v in product(range(1, 49), range(1, 9), (1, 2**7 * 3**3 * 47),
                               ({53: 1}, {53: 2}, {53: 1, 59: 1})):
        extra = [p for p in primes(48) if (a*D) % p == 0]
        for J in range(1, H + 1):
            s, sp, W, b = make_pair(a, J, H, D, v, extra)
            assert gcd(s + J, W) == a*b and gcd(sp + J, W) == a
            pairs += 1
            for j in range(1, 129):
                if j == J:
                    continue
                g, gp = gcd(s+j, W), gcd(sp+j, W)
                if j <= H:
                    assert g == gp <= gcd(a, abs(J-j)) * U(j)
                    early += 1
                else:
                    assert max(g, gp) <= abs(J-j)*U(j)
                    late += 1
    print(f"Progression pairs: {pairs:,}, common positions: {early:,}, later positions: {late:,}")


def changes():
    # Only the small multiplier determines whether newly exposed terms can occur.
    count = 0
    for m, a0, M in product(range(1, 73), range(1, 15), (1, 3)):
        assert sum(d >= a0 for d in divisors(m)) <= m // a0
        for u, up in ((73, 79), (73*79, 83**2), (73**2*83, 79*89)):
            def weight(d):
                small = gcd(d, m)
                if d != small and small < a0:
                    return 0
                return (d**2 + d//7 + 5) % (M+1)
            fixed = sum(weight(d) for d in divisors(m))

            def total(q):
                ds = [c*w for c in divisors(m) for w in factor_divisors(q)]
                assert len(set(ds)) == len(ds) and all(m*q % x == 0 for x in ds)
                return sum(weight(x) for x in ds)

            # Recover the variable part separately by stripping the large primes.
            def extra(q):
                return sum(weight(c*w) for w in factor_divisors(q) if w > 1
                           for c in range(a0, m+1) if m % c == 0)
            t, tp = total(u), total(up)
            assert (t-fixed, tp-fixed) == (extra(u), extra(up))
            assert abs(t-tp)*a0 <= M*m*(len(factor_divisors(u))+len(factor_divisors(up)))
            if m < a0:
                assert t == tp
            count += 1
    print(f"Variable divisor comparisons: {count:,}")


@cache
def factor_divisors(q):
    lo = [d for d in range(1, isqrt(q)+1) if q % d == 0]
    return tuple(lo + [q//d for d in lo if d*d != q])


def repeated_terms():
    # Model the second comparison with R0=1, R=2 and B0=2.
    B0, R0, R = 2, 1, 2
    s = B0 * 2**R0 + 1
    ps = (11, 13, 17, 19, 23)
    assert len(ps) == s
    count = 0
    for a0 in (1, 2, 3, 4):
        for a in range(a0, 2*a0+1):
            for M in (1, 2, 5):
                for m in range(1, M+1):
                    for exps in product((1, 2), repeat=s):
                        witnesses = {p**e for p, e in zip(ps, exps)}

                        def weight(c, w, degree):
                            if w == 1:
                                return (3*c+1) % (M+1)
                            if c < a0:
                                return 0
                            if c == a and w in witnesses:
                                return m
                            if w == 31:
                                return m
                            return M if degree > R else 0

                        # Include every product of the inserted factors with the extra prime 29.
                        changes = 0
                        for powers in product(*(range(e+1) for e in exps+(1,))):
                            w = prod(p**e for p, e in zip(ps+(29,), powers))
                            changes += sum(weight(c, w, sum(powers)) for c in divisors(a))
                        other = sum(weight(c, w, int(w>1)) for c in divisors(a) for w in (1, 31))
                        assert m <= changes-other <= M * B0 * 2**(s*R+R0)
                        count += 1
    print(f"Comparisons with repeated terms: {count:,}")


def counts_and_multiples():
    # Finite models of Section 7. Use eta = 1/k, X = t^k and A_* = 6.
    cap = 6
    examined = groups = divisibilities = covered = 0
    for k, t in product((3, 4), (7, 10, 13)):
        limit = 3*t**k
        # Factor independently of the grouping by multiplier and prime count.
        factors = [[] for _ in range(limit+1)]
        for p in range(2, limit+1):
            if factors[p]:
                continue
            power = p
            while power <= limit:
                for n in range(power, limit+1, power):
                    factors[n].append(p)
                power *= p
        classes = defaultdict(list)
        for d in range(t+1, limit+1):
            c = prod(p for p in factors[d] if p <= t)
            big = [p for p in factors[d] if p > t]
            if c > cap or not big or len(set(big)) != len(big):
                continue
            h = len(big)
            assert d == c*prod(big) and len(factors[d]) == len(factors[c])+h
            assert 1 <= h <= 2*k
            i = (limit//d).bit_length()-1
            x = Fraction(limit, 2**i)
            assert x/2 < d <= x and min(big)**(2*k) > x
            classes[x, c, h].append(d)
            examined += 1
        assert classes
        mass = {}
        for label, ds in classes.items():
            x, c, h = label
            mass[label] = sum(Fraction(1, d) for d in ds)
            assert len(ds)/x <= mass[label] <= 2*len(ds)/x
            groups += 1
        best = max(mass, key=mass.get)
        assert 2*len(classes[best])*len(classes) >= best[0]*sum(mass.values())
        family = {n*n+1 for n in range(3, isqrt(limit-1)+1)}
        for x in {u[0] for u in classes}:
            block = {d for (y, c, h), ds in classes.items() if x == y for d in ds}
            hits = set()
            for d in block:
                for q in factor_divisors(d):
                    if q > cap:
                        assert q > t and q**(2*k) > x and max(factors[q]) > t
                        divisibilities += 1
                    if q in family:
                        hits.add(d)
            cover_bound = sum(x//q for q in family if q**(2*k) > x)
            assert len(hits) <= cover_bound
            covered += len(hits)
    assert covered > 0
    print(f"Dyadic grouping: {examined:,} exponents, {groups:,} nonempty classes")
    print(f"Large divisors: {divisibilities:,} incidences, {covered:,} exponents covered by n^2+1")


def sieve():
    # Two bands, with a collision when the offset is listed twice.
    bands = ((5, 7, 11), (13, 17, 19))
    mod = prod(p for group in bands for p in group)
    offsets = ((1, 1), (1, 2, 3, 1))
    allowed = prod(p-len(set(offsets[i])) for i, group in enumerate(bands) for p in group)
    count = 0
    for z in range(mod):
        hits = [sum((-z) % p in offsets[i] for p in group) for i, group in enumerate(bands)]
        ok = int(max(hits) == 0)
        tops = [comb(h, 2) for h in hits]
        upper = [1-h+t for h,t in zip(hits, tops)]
        assert prod(upper) - tops[0]*upper[1] - tops[1]*upper[0] <= ok <= prod(upper)
        count += ok
    assert count == allowed
    print(f"Two-band inclusion-exclusion: {count:,} survivors among {mod:,} residues")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O.")
    tails()
    progressions()
    changes()
    repeated_terms()
    counts_and_multiples()
    sieve()
