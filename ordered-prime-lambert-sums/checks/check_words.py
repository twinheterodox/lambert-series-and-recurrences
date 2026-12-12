"""Finite word counts, leading coefficients and composite exponents."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import comb, factorial, prod


def word_count(sequence, max_length):
    return Counter(''.join(picked) for length in range(1, max_length + 1)
                   for picked in combinations(sequence, length))


def polynomial(letters, sizes):
    d = len(letters)
    result = Counter()
    for e in product(*(range(n + 1) for n in sizes)):
        if 1 <= sum(e) <= d:
            w = ''.join(x * j for x, j in zip(letters, e))
            result[w] += prod(comb(n, j) for n, j in zip(sizes, e))
    return result


def leading(letters, sizes):
    # Return the degree d part, keeping one coordinate per output word.
    d = len(letters)
    result = Counter()
    for e in product(*(range(d * x + 1) for x in sizes)):
        if sum(e) == d:
            w = ''.join(x * j for x, j in zip(letters, e))
            result[w] += prod(Fraction(x ** j, factorial(j))
                              for x, j in zip(sizes, e))
    return result


def check_counts():
    cases = recovered = 0
    for d in range(1, 6):
        for letters in product('RB', repeat=d):
            for sizes in product(range(3), repeat=d):
                sequence = ''.join(x * n for x, n in zip(letters, sizes))
                assert polynomial(letters, sizes) == word_count(sequence, d)
                cases += 1
            total = Counter()
            for mask in product(range(2), repeat=d):
                sign = (-1) ** (d - sum(mask))
                for w, value in leading(letters, mask).items():
                    total[w] += sign * value
            assert {w: v for w, v in total.items() if v} == {''.join(letters): 1}
            recovered += 1
    return cases, recovered


def factors(m):
    return {p for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29) if m % p == 0}


def check_marks():
    # 4 and 6 have length two. Marks for the length-three test avoid 2,3.
    pool = [5**3, 7**2*11, 13*17*19, 23*29**2]
    extras = [4, 6, 5**4, 7**3*11, 13*17**2*19, 23**2*29**2,
              7*11**2, 29**3]
    family = set(pool + extras)
    others = {x for x in family if not factors(x) & {2, 3}}
    a = b = 0
    for subset in product(range(2), repeat=len(pool)):
        chosen = [m for m, take in zip(pool, subset) if take]
        for m, n in combinations(chosen, 2):
            assert not factors(m) & factors(n)
            assert not any(factors(m) & factors(x) and factors(n) & factors(x)
                           for x in family)
        assert {x for x in family if prod(chosen) % x == 0} == set(chosen)
        a += 1
    primes = sorted(set().union(*(factors(x) for x in others)))
    for mask in product(range(2), repeat=len(primes)):
        marks = {p for p, take in zip(primes, mask) if take}
        if all(len(factors(x) & marks) <= 1 for x in family):
            assert not any(prod(marks) % x == 0 for x in family)
            b += 1
    return a, b


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit('Run without -O')
    cases, recovered = check_counts()
    print(f'Words: {cases} group sizes and color patterns, {recovered} coefficient recoveries.')
    a, b = check_marks()
    print(f'Marks: {a} composite selections and {b} nonneighboring prime selections.')
