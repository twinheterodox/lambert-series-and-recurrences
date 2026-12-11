"""Finite checks of the second set of projections and the two divisions."""

from itertools import combinations, product


def check_digit_images():
    cases = 0
    for radius in range(20, 141):
        digits = range(-radius, radius + 1)
        for offset in range(-(radius // 20), radius // 20 + 1):
            image = {z * (offset - z) for z in digits}
            assert 4 * len(image) <= 3 * len(digits)
            cases += 1
    return cases


def check_two_places():
    a, step, radius = 7, 30, 20
    shifts = {k * a + step * e: k for k in (1, 2, 3, 4) for e in (-1, 0, 1)}
    digits = range(-radius, radius + 1)
    all_outputs = [h * (z + radius) - j * a * z - step * z**2
                   for h in shifts for j in (1, 2) for z in digits]
    radix = max(all_outputs) - min(all_outputs) + 1
    rows = []
    for z, w in product(digits, repeat=2):
        u = z + radius + radix * (w + radius)
        v = a * z + step * z**2 + radix * (2 * a * w + step * w**2)
        rows.append((u, v))
    assert len({u for u, _ in rows}) == len(rows)
    for h, k in shifts.items():
        size = len({h * u - v for u, v in rows})
        if k <= 2:
            assert 4 * size <= 3 * len(rows)
        else:
            assert size == len(rows)
    return len(rows), len(shifts)


def check_divisions():
    primes = (2, 3, 5, 7, 11)
    pairs = tuple(combinations(primes, 2))
    d, q = 2, 3
    cases = 0
    for mask in range(1 << len(pairs)):
        graph = [edge for i, edge in enumerate(pairs) if mask & (1 << i)]
        for powers in product(range(3), repeat=3):
            m = 5**powers[0] * 7**powers[1] * 11**powers[2]
            direct = sum(m % (p * v) == 0 for p, v in graph)
            before = sum((d * m) % (p * v) == 0 for p, v in graph)
            neighbor_count = sum((q * d * m) % (p * v) == 0
                                 for p, v in graph if d in (p, v))
            assert direct == before - neighbor_count + int((d, q) in graph)
            cases += 1
    return cases


if __name__ == "__main__":
    print(f"{check_digit_images()} early digit images met the three-quarters bound.")
    rows, shifts = check_two_places()
    print(f"{rows} two-place rows passed all {shifts} projection checks.")
    print(f"{check_divisions()} two-division identities passed with arbitrary edge sets.")
