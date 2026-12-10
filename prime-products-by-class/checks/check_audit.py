from collections import Counter
from fractions import Fraction
from itertools import product
from math import comb, gcd, isqrt, prod


def factor_multiset(n):
    factors = []
    p = 2
    while p * p <= n:
        while n % p == 0:
            factors.append(p)
            n //= p
        p += 1
    if n > 1:
        factors.append(n)
    return factors


def verify_coefficients(limit):
    degrees = [k for k in product(range(5), repeat=3) if 0 < sum(k) <= 4]
    cases = 0
    for n in range(1, limit + 1):
        direct = Counter()
        for t in range(1, isqrt(n) + 1):
            if n % t:
                continue
            pair = n // t
            for divisor in (t,) if pair == t else (t, pair):
                f = factor_multiset(divisor)
                if len(set(f)) == len(f):
                    direct[tuple(sum(p % 8 == a for p in f) for a in (1, 3, 5))] += all(p % 8 in (1, 3, 5) for p in f)
        counts = [sum(p % 8 == a for p in set(factor_multiset(n))) for a in (1, 3, 5)]
        for k in degrees:
            assert direct[k] == prod(comb(w, j) for w, j in zip(counts, k))
            cases += 1
    print(f'Divisor formula: {cases:,} checks, three classes mod 8')


def verify_array(blocks):
    kmax = 4 * blocks
    jmax = kmax + kmax**2
    radix = 10 * (jmax + 1)
    rows = {(0, 0): 1}
    for i in range(blocks):
        for width, slope in zip((2, 3, radix, 1), range(4*i+1, 4*i+5)):
            du = width * radix**(2*i)
            new = Counter(rows)
            for (u, v), coeff in rows.items():
                new[u + du, v + slope * du] -= coeff
            rows = {point: coeff for point, coeff in new.items() if coeff}
    assert len(rows) == len({u for u, v in rows}) == 12**blocks
    assert rows[0, 0] == 1
    assert all(0 <= v <= kmax*u and abs(c) == 1 for (u, v), c in rows.items())
    for k in range(1, kmax+1):
        marginals = Counter()
        for (u, v), coeff in rows.items():
            marginals[k*u-v] += coeff
        assert not any(marginals.values())
    for k in range(kmax+1, jmax+1):
        assert len({k*u-v for u, v in rows}) == len(rows)
    print(f'Array: {blocks} blocks, {len(rows):,} rows and {(jmax-kmax)*len(rows):,} retained projections')


def crt(pairs):
    modulus = prod(mod for _, mod in pairs)
    representative = sum(res*(modulus//mod)*pow(modulus//mod, -1, mod) for res, mod in pairs)
    return representative % modulus, modulus


def verify_progression():
    # Two rows with a common depth-one numerator and different excess by class.
    rows = [(0, (13, 17, 29, 19, 23), 13), (1, (37, 41, 47, 59, 67), 47)]
    qs = [prod(primes)*repeat for _, primes, repeat in rows]
    a = qs[0]
    step = qs[1]-qs[0]
    assert gcd(*qs) == 1 and step > 0
    stop = 7
    starts = []
    imposed = []
    for u, primes, _ in rows:
        q = qs[u]
        pos = sorted(p for p in primes if p % 4 == (1 if u == 0 else 3))
        residue, rad = crt([(0 - pos.index(p)-1 if p in pos[:2] else 0, p) for p in primes])
        starts.append(step*u)
        imposed.append((starts[-1] + q*residue, q*rad))
    selected = 3*qs[0]
    intervals = [(u, k, k*qs[u]-starts[u]) for u, _, _ in rows for k in range(3, stop+1)]
    marked = []
    for color in (1, 1, 3):
        for p in range(101, 5000, 2):
            if p % 4 != color or factor_multiset(p) != [p] or p in marked:
                continue
            if gcd(p, prod(qs)) == 1 and all((shift-selected) % p for u,k,shift in intervals if (u,k)!=(0,3)):
                marked.append(p)
                imposed.append((-selected, p))
                break
        else:
            raise AssertionError('no marked prime')
    n0, W = crt(imposed)
    factors_of_W = sorted(set(marked).union(*[set(ps) for _, ps, _ in rows]))
    checks = 0
    for j in range(1, 9):
        n = n0+j*W
        assert n+a == n+qs[1]-starts[1]
        for u, primes, _ in rows:
            m, remainder = divmod(n-starts[u], qs[u])
            assert remainder == 0
            for k in range(1, stop+1):
                if k <= 2:
                    for color in (1,3):
                        lost = [p for p in primes if p % 4 == color and (m+k)%p]
                        assert len(lost) == 2
                else:
                    assert {p for p in factors_of_W if (m+k)%p == 0} == (set(marked) if (u,k)==(0,3) else set())
                checks += 1
    print(f'CRT: {checks} positions, repeated factors in both denominators and three marked primes')


def verify_moments():
    primes = (3, 5, 7, 11, 13)
    weights = (2, -1, -3, 1, 2)
    modulus = 17*19*23
    shift = 37
    period = prod(primes)
    observed = Counter(sum(w for p,w in zip(primes, weights) if (modulus*t+shift)%p == 0)
                       for t in range(period))
    model = {0: Fraction(1)}
    for p,w in zip(primes, weights):
        next_model = Counter()
        for k,prob in model.items():
            next_model[k] += prob*(p-1)/p
            next_model[k+w] += prob/p
        model = next_model
    assert {k: Fraction(n, period) for k,n in observed.items()} == model
    second, fourth = [
        sum(Fraction(na*nb, period**2)*(a-b)**j for a,na in observed.items() for b,nb in observed.items())
        for j in (2,4)
    ]
    variances = [2*w*w*Fraction(p-1,p*p) for p,w in zip(primes,weights)]
    assert second == sum(variances)
    assert fourth == 3*second**2 + sum(w*w*v-3*v*v for w,v in zip(weights,variances))
    print(f'Moments: all {period:,} residues, exact signed law and independent-copy second and fourth moments')


verify_coefficients(6001)
for g in range(1, 5):
    verify_array(g)
verify_progression()
verify_moments()
