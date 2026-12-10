#!/usr/bin/env python3
"""Independent finite checks for the mixed prime-product Lambert argument.

Standard-library Python only. These checks validate finite identities and
examples, not the limiting estimates or the irrationality theorem itself.
"""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product
from math import comb, gcd, prod
import json


def prime_factors(n):
    factors = {}
    p = 2
    while p * p <= n:
        while n % p == 0:
            factors[p] = factors.get(p, 0) + 1
            n //= p
        p += 1 if p == 2 else 2
    if n > 1:
        factors[n] = factors.get(n, 0) + 1
    return factors


def sieve(limit):
    is_prime = bytearray(b'\x01') * (limit + 1)
    is_prime[:2] = b'\x00\x00'
    for p in range(2, int(limit ** .5) + 1):
        if is_prime[p]:
            is_prime[p*p::p] = b'\x00' * ((limit - p*p)//p + 1)
    return [p for p in range(2, limit + 1) if is_prime[p]]


def compositions(r, degree):
    return [k for k in product(range(degree + 1), repeat=r)
            if 1 <= sum(k) <= degree]


def coefficient_check(limit, r, colour):
    """Compare enumerated squarefree divisor supports with binomial counts."""
    vectors = compositions(r, 3)
    counts = [[0] * (limit + 1) for _ in range(r)]
    for p in sieve(limit):
        i = colour(p)
        if i is not None:
            for n in range(p, limit + 1, p):
                counts[i][n] += 1
    actual = {k: [0] * (limit + 1) for k in vectors}
    support_sizes = Counter()
    for d in range(2, limit + 1):
        factors = prime_factors(d)
        if any(e != 1 for e in factors.values()):
            continue
        colours = [colour(p) for p in factors]
        if None in colours or len(colours) > 3:
            continue
        k = tuple(colours.count(i) for i in range(r))
        support_sizes[k] += 1
        for n in range(d, limit + 1, d):
            actual[k][n] += 1
    for k in vectors:
        for n in range(1, limit + 1):
            expected = prod(comb(counts[i][n], k[i]) for i in range(r))
            assert actual[k][n] == expected, (n, k)
    return {"limit": limit, "compositions": len(vectors),
            "equalities": limit * len(vectors),
            "squarefree_support_elements": sum(support_sizes.values())}


def mixed_pair_check(limit):
    """Directly enumerate p<q with pq=3 mod 4, independently of the above."""
    primes = sieve(limit)
    coefficient = [0] * (limit + 1)
    support = set()
    for j, p in enumerate(primes):
        for q in primes[j + 1:]:
            if p * q > limit:
                break
            if p * q % 4 == 3:
                support.add(p*q)
                for n in range(p*q, limit + 1, p*q):
                    coefficient[n] += 1
    for n in range(1, limit + 1):
        factors = prime_factors(n)
        expected = sum(p % 4 == 1 for p in factors) * sum(p % 4 == 3 for p in factors)
        assert coefficient[n] == expected
    assert coefficient[1365] == 4
    return {"limit": limit, "support_size": len(support), "coefficient_at_1365": 4}


def signed_array(K):
    """Expand the original product of four difference factors per block."""
    assert K % 4 == 0
    J = K + K*K
    C = 10 * (J + 1)
    terms = {(0, 0): 1}
    for block in range(K // 4):
        scale = C ** (2 * block)
        for i, digit in enumerate((2, 3, C, 1), start=1):
            du, dv = digit * scale, (4*block + i) * digit * scale
            nxt = defaultdict(int)
            for (u, v), sign in terms.items():
                nxt[u, v] += sign
                nxt[u + du, v + dv] -= sign
            terms = {uv: sign for uv, sign in nxt.items() if sign}
    assert len(terms) == 12 ** (K // 4)
    assert set(terms.values()) == {-1, 1}
    assert len({u for u, v in terms}) == len(terms)
    assert all(0 <= v <= K*u for u, v in terms)
    early_fibres = 0
    for k in range(1, K + 1):
        fibres = defaultdict(int)
        for (u, v), sign in terms.items():
            fibres[k*u - v] += sign
        assert not any(fibres.values()), k
        early_fibres += len(fibres)
    for k in range(K + 1, J + 1):
        assert len({k*u - v for u, v in terms}) == len(terms), k
    # Hensel's one-batch planting prescription, checked after division by
    # the invertible factor A=D!: a/A=c, q_u/A=c+u modulo every marked p.
    max_u = max(u for u, v in terms)
    bound = max(abs(k*u-v) for k in range(1, J+1) for u, v in terms)
    c = 2*bound + max_u + 1
    D = 2*(J+1)*(c+max_u+1) + 1
    assert all(0 < c+u < D for u, v in terms)
    marked_brackets = 0
    for k in range(K+1, J+1):
        for u, v in terms:
            bracket = (k-(K+1))*c + k*u-v
            if (u, v, k) == (0, 0, K+1):
                assert bracket == 0
            else:
                assert 0 < abs(bracket) < D
                marked_brackets += 1
    assert (K+2-(K+1))*0 + (K+2)*0-0 == 0  # c=0 would fail.
    return {"K": K, "J": J, "signed_terms": len(terms),
            "zero_early_fibres": early_fibres,
            "retained_projections": (J-K)*len(terms),
            "one_batch_nonzero_brackets": marked_brackets}


def crt(congruences):
    value, modulus = 0, 1
    for residue, m in congruences:
        assert gcd(modulus, m) == 1
        value += modulus * (((residue - value) * pow(modulus, -1, m)) % m)
        modulus *= m
    return value % modulus, modulus


def balance_fixture():
    """Check an existing coherent two-depth/four-tail numerical fixture.

    The fixture numbers come from the December 3 exploration; factorization,
    residue selection, CRT and all checks here are recomputed independently.
    """
    A, a = 210, 55151
    rows = [(0, 0, 1), (1, 1, -1), (3, 6, -1), (4, 7, 1)]
    congruences, data = [], []
    for u, v, sign in rows:
        q = a + A*u
        factors = tuple(prime_factors(q))
        local = []
        for colour in (1, 3):
            selected = [p for p in factors if p % 4 == colour]
            assert len(selected) in (1, 2)
            residues = (0,) if len(selected) == 1 else (-1, -2)
            local.extend(zip(residues, selected))
        t, radical = crt(local)
        assert radical == prod(factors)
        congruences.append((A*v + q*t, q*radical))
        data.append((q, A*v, sign, factors))
    N0, W = crt(congruences)
    N = N0 + W  # Every argument tested below is strictly positive.
    early_checks = retained_checks = 0
    for k in (1, 2):
        fibres = defaultdict(int)
        for q, B, sign, factors in data:
            m, remainder = divmod(N-B, q)
            assert remainder == 0 and m > 0
            loss = tuple(sum(p % 4 == c and (m+k) % p != 0 for p in factors)
                         for c in (1, 3))
            assert loss == (1, 1), (q, k, loss)
            fibres[q*(m+k)] += sign
            early_checks += 1
        assert not any(fibres.values())
    for k in range(3, 5):
        shifts = []
        for q, B, sign, factors in data:
            m = (N-B)//q
            assert gcd(m+k, W) == 1
            shifts.append(k*q-B)
            retained_checks += 1
        assert len(set(shifts)) == len(shifts)
    all_shifts = [k*q-B for k in range(3, 5) for q, B, sign, factors in data]
    assert len(set(all_shifts)) == len(all_shifts)
    # This small fixture is NOT valid at arbitrary later depths. The proof's
    # requirement that D dominate every retained bracket is essential.
    assert gcd((N-data[0][1])//data[0][0] + 5, W) == 13
    return {"early_vector_losses_checked": early_checks,
            "retained_coprimalities_checked": retained_checks,
            "retained_depths": [3, 4], "depth_5_negative_control_gcd": 13,
            "modulus_digits": len(str(W)), "dilations": [q for q, _, _, _ in data]}


def local_balance_checks():
    """Exercise unequal losses, prime powers and ignored primes, at K=1..6."""
    primes = sieve(1000)
    total = 0
    for K in range(1, 7):
        for extras in ((0, 0), (1, 0), (0, 1), (1, 2)):
            M = max(1, K*max(extras))
            factors, local = {}, []
            for i, colour in enumerate((1, 3)):
                selected = [p for p in primes if p > 20 and p % 4 == colour][:M+extras[i]]
                # Deliberately include prime powers: omega counts distinct primes.
                for j, p in enumerate(selected):
                    factors[p] = 2 if j == 0 else 1
                    assigned = j // extras[i] + 1 if extras[i] and j < K*extras[i] else 0
                    local.append((-assigned, p))
            factors[2] = 3  # Outside the two selected classes.
            local.append((0, 2))
            m0, radical = crt(local)
            m = m0 + radical
            q = prod(p**e for p, e in factors.items())
            for k in range(1, K + 1):
                # This set identity is the complete change of distinct factors
                # under multiplication by q, with no factorization of q*(m+k).
                loss = tuple(sum(p % 4 == c and (m+k) % p != 0 for p in factors)
                             for c in (1, 3))
                assert loss == (M, M)
                assert q > 0
                total += 1
    return {"balanced_depth_checks": total, "max_depth": 6,
            "includes_prime_powers_and_unclassified_prime": True}


def full_period_moments():
    primes = (3, 5, 7, 11, 13, 17)
    period = prod(primes)
    q, W0 = 19, 2*19**2*23
    planted = 29*31
    W = W0*planted
    B = 7
    n0 = B + q*planted
    observed = Counter()
    for t in range(period):
        m = (n0 + W*t - B)//q
        assert m % planted == 0
        assert gcd(m, W0) == 1
        counts = tuple(sum(m % p == 0 for p in primes if p % 4 == c) for c in (1, 3))
        observed[counts] += 1
    expected = Counter({(0, 0): 1})
    for p in primes:
        i = 0 if p % 4 == 1 else 1
        nxt = Counter()
        for k, count in expected.items():
            nxt[k] += count*(p-1)
            kp = list(k)
            kp[i] += 1
            nxt[tuple(kp)] += count
        expected = nxt
    assert sum(expected.values()) == period and observed == expected
    # Every joint raw moment through degree four, including the constant.
    moment_count = 0
    for j, k in product(range(5), repeat=2):
        if j+k <= 4:
            lhs = Fraction(sum(x**j*y**k*cnt for (x, y), cnt in observed.items()), period)
            rhs = Fraction(sum(x**j*y**k*cnt for (x, y), cnt in expected.items()), period)
            assert lhs == rhs
            moment_count += 1
    weighted_checks = []
    for g in ((1, 1), (2, -3), (0, -4)):
        distribution = Counter()
        for counts, count in observed.items():
            distribution[sum(a*b for a, b in zip(g, counts))] += count
        V = sum((Fraction(g[0 if p % 4 == 1 else 1]**2 * (p-1), p*p)
                 for p in primes), Fraction())
        D2 = sum((Fraction((u-v)**2*cu*cv, period**2)
                  for u, cu in distribution.items() for v, cv in distribution.items()), Fraction())
        D4 = sum((Fraction((u-v)**4*cu*cv, period**2)
                  for u, cu in distribution.items() for v, cv in distribution.items()), Fraction())
        correction = sum((2*g[0 if p % 4 == 1 else 1]**4 * Fraction(p-1, p*p)
                          * (1-6*Fraction(p-1, p*p)) for p in primes), Fraction())
        assert D2 == 2*V
        assert D4 == 12*V*V + correction
        assert abs(correction) <= 2*max(a*a for a in g)*V
        weighted_checks.append({"g": g, "variance": str(V), "fourth_correction": str(correction)})
    return {"complete_residue_period": period, "joint_count_cells": len(observed),
            "mixed_moments": moment_count, "weighted_difference_checks": weighted_checks}


def counterexample_controls():
    # A scalar loss alone does not determine a mixed polynomial loss.
    assert sum((1, 0)) == sum((0, 1))
    assert (3-1)*(5-0) != (3-0)*(5-1)
    # Diagonal amplification may see no first-order term.
    gradient = lambda x, y: (2*(x-y), -2*(x-y))
    assert gradient(1, 1) == (0, 0) and gradient(1, 2) != (0, 0)
    # A finite class makes a nonconstant polynomial vanish identically.
    for n in range(1, 1001):
        w = int(n % 2 == 0)
        assert w*(w-1) == 0
    # Equal overlapping classes make x-y identically zero as well.
    # Deleting the exceptional prime 2 from omega^2 leaves a mixed term.
    for n in range(1, 1001):
        factors = prime_factors(n)
        odd = sum(p != 2 for p in factors)
        even = int(2 in factors)
        assert len(factors)**2 - odd**2 == 2*even*odd + even
    return {"scalar_loss_insufficiency": True, "diagonal_gradient_failure": True,
            "finite_class_polynomial_failure": True,
            "finite_prime_deletion_identity_checks": 1000}


def main():
    report = {
        "scope": "Finite exact identities only; not a proof of asymptotic estimates or irrationality.",
        "coefficients_mod4": coefficient_check(20000, 2, lambda p: (0 if p % 4 == 1 else 1) if p != 2 else None),
        "coefficients_three_classes": coefficient_check(15000, 3, lambda p: {1: 0, 2: 1, 4: 2}.get(p % 5)),
        "mixed_pairs_mod4": mixed_pair_check(20000),
        "signed_arrays": [signed_array(K) for K in (4, 8, 12)],
        "coherent_CRT_fixture": balance_fixture(),
        "local_balancing": local_balance_checks(),
        "moments": full_period_moments(),
        "negative_controls": counterexample_controls(),
    }
    print(json.dumps(report, indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
