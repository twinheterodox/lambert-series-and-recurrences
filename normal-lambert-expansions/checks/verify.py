"""Exact finite examples for Normal Lambert expansions and sparse recovery."""

from bisect import bisect_left, bisect_right
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import gcd, isqrt, lcm


def divisors(n):
    return {d for i in range(1, isqrt(n) + 1) if n % i == 0 for d in (i, n // i)}


def factors(n):
    result = {}
    p = 2
    while p * p <= n:
        while n % p == 0:
            n //= p
            result[p] = result.get(p, 0) + 1
        p += 1
    if n > 1:
        result[n] = 1
    return result


def total(word):
    return sum((F(d, (1 << i) - 1) for i, d in enumerate(word, 1)), F(0))


def prefix_examples():
    prefix = (0, 0, 3, 0, 1, 1)
    t = F(1, 2) - total(prefix)
    assert t == F(13, 558) and F(1, 64) <= t < F(1, 32)
    bound = F(1, 128) - F(3, 2) * F(4, 9) * F(1, 4**6)
    assert bound == F(47, 6144)
    print("Six-place remainder", t, "lower bound for split length", bound)
    left = (0, 1, 0, 2, 0, 0)
    right = (0, 0, 2, 2, 0, 3)
    assert total(left) == total(right) == F(7, 15)
    assert 0 < F(1, 2) - total(left) == F(1, 30) < F(3, 64)
    print("Two prefixes with the same remainder", F(1, 30))

    # Direct enumeration vs. two lists of binary partial sums. Sandwich
    # the true remaining capacity using 32 more terms and a geometric bound.
    counts = []
    for n in range(1, 10):
        unit = lcm(2, *((1 << j) - 1 for j in range(1, n + 1)))
        weights = [unit // ((1 << j) - 1) for j in range(1, n + 1)]
        target = unit // 2
        low = 3 * unit * sum(F(1, (1 << j) - 1) for j in range(n + 1, n + 33))
        high = low + F(6 * unit, 1 << (n + 32))
        rows = sorted(sum(a * w for a, w in zip(word, weights))
                      for word in product(range(2), repeat=n))
        assert all((v - u) * 2**n > unit for u, v in zip(rows, rows[1:]))
        direct = sum(0 < target - sum(a * w for a, w in zip(word, weights)) < low
                     for word in product(range(4), repeat=n))
        paired = sum(bisect_left(rows, target - 2 * v)
                     - bisect_right(rows, target - 2 * v - high) for v in rows)
        assert direct == paired
        counts.append(direct)
    print("Extendible prefixes of 1/2, lengths 1 through 9", *counts)


def short_relations():
    unit = lcm(*(2**i - 1 for i in range(1, 7)))
    weights = [unit // (2**i - 1) for i in range(1, 7)]
    hits = []
    for row in product(range(-3, 4), repeat=6):
        if any(row) and sum(a * w for a, w in zip(row, weights)) == 0:
            hits.append(row)
    assert hits and all(c[1] and max(map(abs, c)) == 3 for c in hits)
    assert [i + 1 for i in range(6) if all(c[i] for c in hits)] == [2]
    print("Nonzero six-place relations among", 7**6, "signed differences", len(hits))
    for c in hits:
        print(" ", *c)


def mixed_alphabets():
    # Independent finite comparisons for non-power alphabets. Duplicated
    # partial sums in the free row are counted with their multiplicities.
    for b, k in ((2, 3), (3, 2)):
        q = b*k
        counts = []
        for n in range(1, 7):
            unit = lcm(2, *(b**j - 1 for j in range(1, n+1)))
            weights = [unit // (b**j-1) for j in range(1, n+1)]
            target = unit // 2
            low = (q-1)*unit*sum(F(1, b**j-1) for j in range(n+1, n+33))
            high = low + F(2*(q-1)*unit, (b-1)*b**(n+32))

            def sums(size):
                return (sum(a*w for a, w in zip(word, weights))
                        for word in product(range(size), repeat=n))

            direct = sum(0 < target - t < low for t in sums(q))
            lowrow = sorted(sums(b))
            assert all((v-u)*b**n > unit for u, v in zip(lowrow, lowrow[1:]))
            by_rows = sum(bisect_left(lowrow, target-b*t)
                          - bisect_right(lowrow, target-b*t-high) for t in sums(k))
            assert by_rows == direct
            counts.append(direct)
        print("Six choices, base", b, "prefix counts through length 6", *counts)

    placements = gaps = distances = 0
    for b in range(2, 11):
        for k in range(2, 9):
            # The admissible R intervals in the placement step leave no gap.
            ends = sorted(F(i)+F(j, b) for i in range(k) for j in range(2))
            eps = F(1, 2*b)
            assert ends[0] == 0 and ends[-1]+1-eps >= k
            assert all(v+eps <= u+1-eps for u, v in zip(ends, ends[1:]))
            placements += len(ends)

            h = 1
            while 2*(k-1) >= b**h-1:
                h += 1
            inds = [3+j*h for j in range(1, 5)]
            unit = lcm(*(b**i-1 for i in inds))
            weights = [unit//(b**i-1) for i in inds]
            ys = sorted(b * sum(a*w for a, w in zip(word, weights))
                        for word in product(range(k), repeat=len(inds)))
            assert all(2*(v-u) >= b*weights[-1] for u, v in zip(ys, ys[1:]))
            distances += len(ys)-1

        # Right endpoints of every gap created at a fixed level in K_2.
        for level in range(3, 7):
            w = F(1, b**level-1)
            lo = F(1, b**level)
            hi = lo/(1-lo/b)
            assert 0 < w-hi <= w-lo <= 2*lo**2
            unit = lcm(*(b**i-1 for i in range(3, level+1)))
            weights = [unit//(b**i-1) for i in range(3, level+1)]
            right = sorted(sum(a*w for a, w in zip(seq, weights))
                           for seq in product(range(b), repeat=level-2) if seq[-1])
            assert all((v-u)*b**level > unit for u, v in zip(right, right[1:]))
            gaps += len(right)
    print("Placement intervals", placements, "gap endpoints", gaps,
          "successive spacings of free sums", distances)


def isolated_block():
    # Include the direct read of D_i on each edge, as well as B_i.
    # Check the picture first, then three prime divisors of one position.
    def graph(v, m, L, primes):
        exposed = {v//p+1: p for p in primes}
        assert all(v % p == 0 and p > 2*L and v//p > m for p in primes)
        edges = {}
        accesses = []

        def visit(w, mult):
            assert 0 <= mult*w - v < mult*L
            for j in range(w, w+L):
                if j in exposed:
                    accesses.append((mult, w, j))
            if w not in edges:
                edges[w] = [(i, h) for h in range(L)
                            for i in sorted(divisors(w+h)) if m < i < w+h]
            for i, h in edges[w]:
                assert i+L <= w and i not in exposed
                visit(i, mult*((w+h)//i))

        visit(v, 1)
        assert sorted(accesses) == sorted((p, v//p, v//p+1) for p in primes)
        return edges

    graph(2640, 200, 5, [11])
    print("In the figure only direct division by 11 reaches free digit 241.")
    v, m, L, primes = 11*13*17*24, 1000, 5, [11, 13, 17]
    edges = graph(v, m, L, primes)
    selected = [v//p+1 for p in primes]
    print("Three free inputs at", *selected, "for position", v)
    trials = 0
    for b, k in ((2, 2), (2, 3), (3, 2), (3, 3), (4, 3), (4, 4),
                 (6, 2), (6, 5), (6, 6), (6, 7)):
        for denom in (1, 37):
            # Zero prefixes, target 1/denom. An unrestricted computation
            # does not require this prefix to represent the target.
            unit = denom*b**L
            weights = [denom*b**(L-1-j) for j in range(L)]
            constants = {w: pow(b, w-1, denom)*b**L for w in edges}
            D = {w+j: (w+j+(w+j)**2//3) % k for w in edges for j in range(L)}
            base = None
            phases = Counter()
            for free in product(range(k), repeat=3):
                D.update(zip(selected, free))
                B = {}
                for w in sorted(edges):
                    z = constants[w] - sum(b*D[w+h]*weights[h] for h in range(L))
                    z -= sum((B[i]+b*D[i])*weights[h] for i, h in edges[w])
                    B[w] = (z % unit)*b//unit
                if base is None:
                    base = z
                assert (z-base-sum(free)*(unit//b)) % unit == 0
                phases[(z-base) % unit] += 1
                trials += 1
            # Compare the whole histogram to the cyclic convolution of
            # the single-digit law. This tests every character at once.
            reference = Counter({0: 1})
            for _ in selected:
                step = Counter()
                for r, count in reference.items():
                    for d in range(k):
                        step[(r+d*(unit//b)) % unit] += count
                reference = step
            assert phases == reference
            if k % b == 0:
                assert set(phases.values()) == {k**3//b}
    print("Three-prime phase comparisons", trials)


def geometric():
    # Check (i) at finite words as an identity modulo one. Reading an
    # initial block of length n in base b shifts its terms into integers.
    ordinary = columns = 0
    for b, k in ((2, 2), (2, 3), (3, 2), (4, 2)):
        size = 4
        den = b**size
        for word in product(range(b*k), repeat=size):
            x = sum(d*b**(size-i) for i, d in enumerate(word, 1))
            low = sum((d % b)*b**(size-i) for i, d in enumerate(word, 1))
            for n in range(size):
                suffix = sum((d//b)*b**(size+n+1-i)
                             for i, d in enumerate(word, 1) if i > n+1)
                assert ((x-low)*b**n-suffix) % den == 0
                ordinary += 1
    # Count every word at every possible offset in two columns.
    for q, r in ((2, 2), (2, 3), (2, 4), (3, 2), (6, 2)):
        strings = list(product(range(q), repeat=2*r))
        for a in range(1, r+2):
            for j in range(r):
                freq = Counter(seq[j:j+a] for seq in strings)
                assert len(freq) == q**a and set(freq.values()) == {q**(2*r-a)}
                columns += len(freq)
    print("Integer-base shift identities", ordinary, "interleaving word counts", columns)


def valuation(n, p):
    assert n > 0
    a = 0
    while n % p == 0:
        n //= p
        a += 1
    return a


def paired_progressions():
    # Construct the actual common modulus, then independently inspect gcds.
    count = corners = positions = 0
    for J, H in ((1, 6), (3, 8), (5, 12)):
        base = {p for p in range(2, 4*H+1) if len(divisors(p)) == 2}
        for d in range(2, 1001):
            f = factors(d)
            P, p = max((l**u, l) for l, u in f.items())
            if P <= 4*H:
                continue
            primes = base | set(factors(d*J))
            m = d // P
            coeff = Counter()
            count += 1
            for k in sorted(divisors(m)):
                if any(v > 1 for v in factors(k).values()):
                    continue
                corners += 1
                e = (d // k, d // (k*p))
                residues = [0, 0]
                W = 1
                for l in sorted(primes):
                    z = [J, J]
                    if d*J % l == 0:
                        for side in (0, 1):
                            u = valuation(e[side], l)
                            extra = l//2 if not u or (side and l == p) else 1
                            z[side] = (J*l + extra)*l**u
                    power = 1 + max(valuation(t+j-J, l)
                                    for t in z for j in range(1, H+1))
                    mod = l**power
                    for side in (0, 1):
                        a = residues[side]
                        residues[side] += W * (((z[side]-J-a) * pow(W, -1, mod)) % mod)
                    W *= mod
                for j in range(1, H+1):
                    g = tuple(gcd(y+j, W) for y in residues)
                    assert all(gcd((y+j)//u, W) == 1 for y, u in zip(residues, g))
                    if j == J:
                        assert g == e
                    else:
                        assert g[0] == g[1]
                    positions += 1
                for c in divisors(e[0]) - divisors(e[1]):
                    coeff[c] += (-1)**len(factors(k))
            assert {c: val for c, val in coeff.items() if val} == {d: 1}
    print("Mobius identities", count, "paired progressions", corners,
          "matched or central offsets", positions)


def half_prefix(length):
    # At the start of place n, hold 2^(n+L) times the remainder after
    # the previous choices, omitting contributions beyond n+L. After
    # subtracting the new digit, shift and include the next column.
    L = 30
    grid = 1 << L
    value = grid
    a = [0]*(length+1)
    repeated = [0]*(length+L+1)
    initial = (0, 0, 3, 0, 1, 1)
    for n in range(1, length+1):
        digit = initial[n-1] if n <= 6 else value//grid - 1
        assert 0 <= digit <= 3
        a[n] = digit
        if digit:
            for j in range(2*n, length+L+1, n):
                repeated[j] += digit
            weight = grid if n > L else sum(1 << i for i in range(L, -1, -n))
            value -= digit * weight
        if n <= 64:
            exact = 2**(n+L) * (F(1, 2) - total(a[1:n+1]))
            assert 0 <= value - exact <= 3*(n+L+2)
        if n < length:
            value = 2*value - repeated[n+L+1]

    # Independent residue check with a single prime modulus. For each chosen
    # index sum all its copies through the cut as a finite geometric series.
    # The recurrence and tail bound above give the certificate over Z.
    prime = 1_000_000_007
    cut = length + L
    powers = [1]
    for _ in range(cut):
        powers.append(2*powers[-1] % prime)
    residue = powers[cut-1]
    for j, digit in enumerate(a):
        if not digit:
            continue
        if 2*j > cut:
            row = powers[cut-j]
        else:
            assert powers[j] != 1
            row = (powers[cut] - powers[cut % j])*pow(powers[j]-1, -1, prime)
        residue -= digit*row
    assert (value - residue) % prime == 0
    assert 3*(cut+2) < value < 3*grid
    print("Prefix length", length, "cut", cut, "truncated scaled remainder", value)
    print("Positive lower bound", value - 3*(cut+2), "upper bound", value,
          "capacity exceeds", 3*grid)
    return a


def demo():
    plus, minus = 56080, 776800
    a = half_prefix(minus + 12)
    requested = set()
    scaled, tail = [], F(0)
    for y, centre in ((plus, 17), (minus, 1)):
        observed, small = set(), []
        reading = 0
        for j in range(1, 13):
            d = y+j
            large = d
            for p in (2, 3, 5, 7, 11, 13, 17):
                while large % p == 0:
                    large //= p
            g = d // large
            small.append(g)
            queries = divisors(d) - divisors(g)
            assert queries == {c*v for c in divisors(g) for v in divisors(large) if v > 1}
            observed.update(queries)
            reading += sum(a[i] for i in queries) << (12-j)
        assert small == [1, 78, centre, 28, 15, 2, 1, 72, 11, 10, 21, 4]
        print("y", y, "fixed parts", *small, "observations", len(observed), "4096 C", reading)
        scaled.append(reading)
        requested.update(observed)
        tail += 3*(sum(F(len(divisors(y+j)), 2**j) for j in range(13, 40))
                   + F(y+41, 2**39))
    assert tail == F(2922476811, 274877906944) < F(1, 16)
    assert len(requested) == 165 and min(requested) == 19
    assert scaled == [23137, 48221]
    diff = (scaled[1]-scaled[0]) % 4096
    digit = ((diff+256)//512) % 8
    assert diff == 508 and digit == a[17] == 1
    print("Tail bound", tail, "4096 times residue", diff, "decoded", digit, "actual", a[17])
    print("All", len(requested), "distinct observations in order, position=choice")
    items = [str(i) + "=" + str(a[i]) for i in sorted(requested)]
    for i in range(0, len(items), 8):
        print(" ".join(items[i:i+8]))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Please run without optimization.")
    prefix_examples()
    short_relations()
    mixed_alphabets()
    isolated_block()
    geometric()
    paired_progressions()
    demo()
    print("All finite checks passed.")
