"""Independent finite checks for the line-spread manuscript."""

from collections import Counter
from itertools import combinations, product
from math import comb

from src.spreads.binary import Span, boundary, exceptional, field_spread, line
from src.spreads.bounds import counts


def direct(row):
    """Read the off-diagonal entries of the binary quadratic moments."""
    return sum(
        (sum((x >> i & 1) * (x >> j & 1) for x in row) % 2) << k
        for k, (i, j) in enumerate(combinations(range(6), 2))
    )


def all_lines():
    return {tuple(sorted((x, y, x ^ y))) for x, y in combinations(range(1, 64), 2)}


def binary_closure(generators):
    vals = {0}
    for v in generators:
        vals.update([x ^ v for x in vals])
    return vals


def f(x, y):
    # Multiplication on exponents of ω, with 1, ω, ω² encoded as 1, 2, 3.
    return (x + y - 2) % 3 + 1 if x * y else 0


def sq(x):
    return f(x, x)


def mixed(p, t):
    x, y, z = p
    a, b, c = t
    return (
        f(c, y) ^ f(sq(c), x) ^ f(z, b) ^ f(sq(z), a),
        f(x, b) ^ f(a, y) ^ f(c, sq(x)) ^ f(z, sq(a)),
        f(sq(x), b) ^ f(sq(a), y),
    )


def pack(p):
    x, y, z = p
    return x + 4 * y + 16 * z


def split(x):
    return (x & 3, (x >> 2) & 3, x >> 4)


def check_shear(lines):
    expected = {
        line(x, pack((f(2, a), f(3, b), f(3, c) ^ f(sq(a), b))))
        for x in range(1, 64)
        for a, b, c in [split(x)]
    }
    found = {t for t in lines if mixed(split(t[0]), split(t[1])) == (0, 0, 0)}
    assert len(expected) == 21 and found == expected
    twist = {
        tuple(sorted(pack((a, sq(b), sq(c))) for a, b, c in map(split, t)))
        for t in exceptional()
    }
    assert found == twist
    examples = 0
    for k, j in product(range(4), repeat=2):
        A = {(f(k, x), f(k, y), 1) for x, y in ((2, 0), (0, 3), (1, 1))}
        B = {(f(j, x), f(j, y), 2) for x, y in ((1, 0), (0, 1), (2, 3))}
        cnt = Counter(mixed(p, t) for p, t in product(A, B))
        examples += sum(cnt.values())
        assert all(m == k ^ j for m, _, _ in cnt)
        if k == j and k:
            assert cnt[0, 0, 0] == 3
            del cnt[0, 0, 0]
            assert all(n for _, n, _ in cnt)
        assert max(cnt.values()) == 1
    assert examples == 100
    print("Shear equations:", len(found), "lines and", examples, "transverse pairs")


def check_designs(rows):
    """Build the two binary incidence matrices directly on 64 points."""
    lines, fibers = set(), []
    for u, v, w in rows:
        for x in range(64):
            lines.add(tuple(sorted((x, x ^ u, x ^ v, x ^ w))))
        for a, b in product(range(2), repeat=2):
            fibers.append(
                tuple(
                    x
                    for x in range(64)
                    if (x & u).bit_count() % 2 == a and (x & v).bit_count() % 2 == b
                )
            )
    for blocks, k, lam, expected_rank in ((lines, 4, 1, 51), (fibers, 16, 5, 16)):
        assert all(len(block) == k for block in blocks)
        pairs = Counter(pair for block in blocks for pair in combinations(block, 2))
        assert len(pairs) == comb(64, 2) and set(pairs.values()) == {lam}
        matrix = [[int(x in block) for x in range(64)] for block in blocks]
        assert rank_mod(matrix, 2) == expected_rank


def check_binary():
    lines = all_lines()
    assert len(lines) == 651
    check_shear(lines)
    subs = 0
    for rows in (field_spread(3), exceptional(), boundary()):
        span = binary_closure(map(direct, rows))
        assert len(span) == 512
        assert {t for t in lines if direct(t) in span} == set(rows)
        if len(rows) < 21:
            continue
        check_designs(rows)
        # Independently group all 2^15 ambient tests by restriction to the span.
        hist = Counter(
            sum((m & direct(row)).bit_count() % 2 == 0 for row in rows)
            for m in range(1 << 15)
        )
        assert hist.pop(21) == 64
        assert hist == {z: v * 64 for z, v in Span(rows, 6).sections().items()}
        cols = list(map(direct, rows))
        for omitted in range(4):
            for idx in combinations(range(21), omitted):
                assert (
                    binary_closure(v for j, v in enumerate(cols) if j not in idx)
                    == span
                )
                subs += 1
    assert subs == 2 * sum(comb(21, i) for i in range(4))
    print("Both spreads give incidence ranks 51 and 16")
    print(
        "Binary closure:",
        len(lines),
        "candidate lines,",
        subs,
        "subsets and",
        2 * (1 << 15),
        "ambient tests",
    )
    # Scattered four-space for the sheared example: z = x² + ω y².
    flat = {pack((x, y, sq(x) ^ f(2, sq(y)))) for x, y in product(range(4), repeat=2)}
    chosen = [t for t in exceptional() if flat.intersection(t)]
    assert len(chosen) == 15 and len(binary_closure(map(direct, chosen))) == 256
    assert all(len(flat.intersection(t)) == 1 for t in chosen)
    print("Exceptional section:", len(chosen), "lines of rank 8")


def rank_mod(rows, p):
    basis = {}
    for v in rows:
        a = list(v)
        while any(a):
            k = next(i for i, x in enumerate(a) if x)
            if k not in basis:
                basis[k] = [x * pow(a[k], -1, p) % p for x in a]
                break
            a = [(x - a[k] * y) % p for x, y in zip(a, basis[k])]
    return len(basis)


def odd_example(q, d):
    """Prime q, field extension by the square root of the first nonsquare."""
    c = next(a for a in range(2, q) if pow(a, (q - 1) // 2, q) == q - 1)
    pairs = list(combinations(range(2 * d), 2))
    points = set()
    allrows = []
    chosen = []
    for start in range(d):
        for rest in product(range(q), repeat=2 * (d - 1 - start)):
            v = (0,) * (2 * start) + (1, 0) + rest
            u = tuple(z for x, y in zip(v[::2], v[1::2]) for z in (c * y % q, x))
            row = tuple((v[i] * u[j] - v[j] * u[i]) % q for i, j in pairs)
            allrows.append(row)
            if row[pairs.index((2 * d - 3, 2 * d - 1))] == 0:
                chosen.append(row)
            for a, b in product(range(q), repeat=2):
                if a == b == 0:
                    continue
                z = tuple((a * x + b * y) % q for x, y in zip(u, v))
                assert z not in points
                points.add(z)
    assert len(points) == q ** (2 * d) - 1
    params = counts(q, d)
    assert len(allrows) == params["full_spread"] and rank_mod(allrows, q) == d * d
    assert (
        len(chosen) == params["max_at_rank_minus_one"]
        and rank_mod(chosen, q) == d * d - 1
    )
    print(f"Field example q={q}, d={d}:", len(chosen), "of", len(allrows), "lines")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    check_binary()
    for q, d in [(3, 2), (3, 3), (3, 4), (5, 3), (7, 3)]:
        odd_example(q, d)
