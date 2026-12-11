"""Independent finite checks for the linked arbitrary-prime-classes manuscript.

Run with python3 verify.py. The full-depth row tests use the manuscript's
parameters. The CRT test uses a smaller, deliberately constructed finite model.
"""

from collections import Counter
from itertools import combinations, product
from math import comb, gcd, isqrt, lcm, prod


def divisor_check():
    colours = ((2, 11, 19), (3, 17, 37, 43), (7, 13, 23))
    limit = 2048
    direct = [Counter() for _ in range(limit + 1)]
    subsets = [
        [subset for k in range(len(group) + 1) for subset in combinations(group, k)]
        for group in colours
    ]
    for selection in product(*subsets):
        divisor = prod(prod(group) for group in selection)
        pattern = tuple(map(len, selection))
        for n in range(divisor, limit + 1, divisor):
            direct[n][pattern] += 1
    patterns = list(product(*(range(len(group) + 1) for group in colours)))
    for n in range(1, limit + 1):
        omega = tuple(sum(n % p == 0 for p in group) for group in colours)
        for pattern in patterns:
            assert direct[n][pattern] == prod(comb(x, k) for x, k in zip(omega, pattern))
    print(f"Divisor identity: {limit} integers x {len(patterns)} patterns.")


def rows_for(K, J):
    radix = 10 * (J + 1)
    vectors = []
    for index in range(K):
        block, position = divmod(index, 4)
        x = (2, 3, radix, 1)[position] * radix ** (2 * block)
        vectors.append((x, (index + 1) * x))
    coeff = Counter()
    for size in range(K + 1):
        for subset in combinations(vectors, size):
            point = (sum(x for x, _ in subset), sum(y for _, y in subset))
            coeff[point] += (-1) ** size
    return sorted((x, y, s) for (x, y), s in coeff.items() if s)


def array_check():
    for K in (4, 8, 12):
        J = K ** 4
        rows = rows_for(K, J)
        assert len(rows) == len({x for x, _, _ in rows}) == 12 ** (K // 4)
        assert rows[0] == (0, 0, 1)
        assert all(0 <= y <= K * x and abs(sign) == 1 for x, y, sign in rows)
        for depth in range(1, K + 1):
            fibres = Counter()
            for x, y, sign in rows:
                fibres[depth * x - y] += sign
            assert all(value == 0 for value in fibres.values())
        for depth in range(K + 1, J + 1):
            values = {depth * x - y for x, y, _ in rows}
            assert len(values) == len(rows) and min(values) == 0
        print(f"K={K}: {len(rows)} rows from {2**K} subsets; all {K} early depths"
              f" balanced; all {J-K} retained depths separated ({(J-K)*len(rows)} positions).")


def crt(equations):
    value, modulus = 0, 1
    for residue, factor in equations:
        if factor == 1:
            continue
        step = ((residue - value) * pow(modulus, -1, factor)) % factor
        value += step * modulus
        modulus *= factor
    return value, modulus


def primes_after(bound):
    candidate = bound + 1
    while True:
        if all(candidate % j for j in range(2, isqrt(candidate) + 1)):
            yield candidate
        candidate += 1


def row_modulus_check():
    primes = [p for p in range(2, 257) if all(p % j for j in range(2, isqrt(p)+1))]
    repeated_lifts = 0
    for q in range(2, 257):
        radical = prod(p for p in primes if q % p == 0)
        B = 2*q + 17
        signatures = {}
        for m in range(q):
            n_residue = (B + q*m) % (q*radical)
            # Each gcd records exactly which denominator primes survive at this depth.
            signature = tuple(gcd(m+depth, radical) for depth in range(1, 9))
            if n_residue in signatures:
                assert signatures[n_residue] == signature
                repeated_lifts += 1
            else:
                signatures[n_residue] = signature
        assert len(signatures) == radical
    print(f"Original q rad(q) modulus: q=2 through 256; {repeated_lifts} extra lifts "
          "modulo q^2 preserve the divisor signatures at eight depths.")


def crt_check(use_small_separator):
    K, J, M = 4, 8, 4
    kappa = K + 1
    rows = rows_for(K, J)
    retained = range(kappa, J + 1)
    small = (2, 3, 5, 7, 11)
    h = 3 * 7  # Two primes from the remaining class.
    projections = [[depth*x - y for x, y, _ in rows] for depth in retained]
    xi = [x for x, _, _ in rows]
    max_delta = max(abs(depth*x-y) for x, y, _ in rows for depth in range(1, J+1))
    H = 1 if use_small_separator else 1 + max(xi) + 2*max_delta
    # Include every possible small obstruction in A. This replaces D! in the model.
    A = lcm(*range(2, 24))
    for values in [xi, *projections]:
        for x, y in combinations(values, 2):
            A = lcm(A, abs(x-y))
    bound = max(H + max(xi), max_delta + J*H, J + h, 23)
    fresh = primes_after(bound)
    equations = [(1, A)]
    usable = [{13, 17}, {19, 23}]
    assignments = [[] for _ in rows]
    for u, (x, _, _) in enumerate(rows):
        for i, colour in enumerate(usable):
            excess = (u+i) % 2
            for j in range(M + excess):
                p = next(fresh)
                colour.add(p)
                # Deliberately impose a repeated row prime on an assigned reserve.
                multiplicity = 2 if (u, i, j) == (0, 1, 0) else 1
                equations.append((-A*x, p**multiplicity))
                if multiplicity == 2:
                    repeated = p
                if excess and j < K:
                    assignments[u].append((p, j+1))
    marks = [{next(fresh) for _ in range(count)} for count in (4, 8)]
    for colour, marked in zip(usable, marks):
        colour.update(marked)
        equations.extend((A*H, p) for p in marked)
    marks_all = set.union(*marks)
    a, period = crt(equations)
    a += period
    qs = [a+A*x for x in xi]
    Bs = [A*y for _, y, _ in rows]
    assert all(gcd(q, v) == 1 for q, v in combinations(qs, 2))
    assert qs[0] % repeated**2 == 0
    n_eqs = []
    for q, B, assigned in zip(qs, Bs, assignments):
        remainder = q
        residues = []
        for p, depth in assigned:
            power = 1
            while remainder % p == 0:
                remainder //= p
                power *= p
            residues.append((-depth, power))
        residues.append((0, remainder))
        t, period_t = crt(residues)
        assert period_t == q
        # q^2 is a multiple of q rad(q); factoring the uncoloured cofactors is unnecessary.
        n_eqs.append((B + q*t, q*q))
    n_eqs.extend((-kappa*a, p) for p in marks_all)
    n_eqs.extend((h-kappa, p) for p in small)
    n0, W = crt(n_eqs)
    n0 += W
    rare = next(p for p in primes_after(bound) if (A*W) % p)
    palettes = [*usable, {*small, rare}]
    all_q = prod(qs)
    bad_samples = {}
    for u, (q, B) in enumerate(zip(qs, Bs)):
        start = (n0-B)//q
        for depth in retained:
            j = -(start+depth) * pow(W//q, -1, rare) % rare
            bad_samples.setdefault(j, set()).add((u, depth))
    target = (0, kappa)
    bad_target = next(j for j, positions in bad_samples.items() if target in positions)
    bad_elsewhere = next(j for j, positions in bad_samples.items() if target not in positions)
    good = next(j for j in range(rare) if j not in bad_samples)

    def counts(n):
        return tuple(sum(n % p == 0 for p in group) for group in palettes)

    def polynomial(count):
        x, y, z = count
        return (z-1)*(x-y)**2 + z**4

    for sample in (good, bad_target, bad_elsewhere):
        n = n0 + W*sample
        early_sums = Counter()
        observed_rare = set()
        for u, ((x, y, sign), q, B) in enumerate(zip(rows, qs, Bs)):
            m, rem = divmod(n-B, q)
            assert rem == 0 and m > 0
            for depth in range(1, J+1):
                argument = m + depth
                omega = counts(argument)
                if depth <= K:
                    numerator = n + depth*a + A*(depth*x-y)
                    losses = tuple(x1-x2 for x1, x2 in zip(counts(numerator), omega))
                    assert losses == (M, M, 0)
                    early_sums[depth] += sign*polynomial(omega)
                else:
                    selected = (u, depth) == target
                    assert gcd(argument, all_q) == 1
                    assert {p for p in marks_all if argument % p == 0} == (marks_all if selected else set())
                    assert all((argument-(h+depth-kappa)) % p == 0 for p in small)
                    if argument % rare == 0:
                        observed_rare.add((u, depth))
                    if selected:
                        assert omega[2] == 2 + (sample == bad_target)
                        assert omega[0] >= 4 and omega[1] >= 8
        assert not any(early_sums.values())
        assert observed_rare == bad_samples.get(sample, set())
    print(f"CRT model H={H}: two usable classes, one remaining class, a repeated"
          f" denominator prime; all {len(rows)*J*3} positions checked over three samples.")


if __name__ == "__main__":
    divisor_check()
    array_check()
    row_modulus_check()
    crt_check(False)
    crt_check(True)

