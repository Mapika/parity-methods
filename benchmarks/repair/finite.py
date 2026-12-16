"""Reproduce the finite certificates of the classification and packing paper.

Run with Python 3.12 from the repository root. No third-party packages.
"""

from collections import Counter
from functools import reduce
from itertools import combinations
from operator import xor
from pathlib import Path
import sys

from independent import product, rank

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from src.repair import other  # noqa: E402
from src.repair.binary import Field  # noqa: E402


def power(x, exponent, poly=0x43):
    y = 1
    while exponent:
        if exponent & 1:
            y = product(y, x, poly)
        x = product(x, x, poly)
        exponent >>= 1
    return y


def gold(x):
    y = product(2, power(x, 3), 0x43)
    return y ^ power(y, 8)


def columns():
    """Exceptional code, Walsh basis and identification with DMT Example 9."""
    v = (1, 9, 49, 33, 53, 39)
    coefficients = (23, 22, 15)
    assert rank(v) == 6 and rank(coefficients) == 3
    assert all(power(z, 8) == z for z in coefficients)
    quadratics = ((16, 25, 34), (15, 24, 35, 36), (14, 23, 36, 56))
    for i, j in combinations(range(6), 2):
        actual = gold(v[i] ^ v[j]) ^ gold(v[i]) ^ gold(v[j])
        code = 10 * (i + 1) + j + 1
        assert actual == reduce(
            xor, (z for z, terms in zip(coefficients, quadratics) if code in terms), 0
        )
    cols = [1 | (x << 1) | (gold(x) << 7) for x in range(64)]
    assert rank(cols) == 10
    pairs = Counter(cols[i] ^ cols[j] for i, j in combinations(range(64), 2))
    assert set(pairs.values()) == {4}

    def neighborhood(x):
        return {y for y in range(64) if gold(x) ^ gold(y) == gold(x ^ y)}

    assert neighborhood(1) == {0, 1, 8, 9, 48, 49, 56, 57}
    assert neighborhood(8) == {0, 1, 2, 3, 8, 9, 10, 11}
    assert len({frozenset(neighborhood(x)) for x in range(1, 64)}) == 63
    return cols


def move(values, delta):
    return {(i + delta) % 21 for i in values}


def longest_choice(banned):
    """Independence number of the remaining paths in the step-five cycle."""
    total = length = 0
    start = min(banned)
    for i in range(1, 22):
        if (start + 5 * i) % 21 in banned:
            total += (length + 1) // 2
            length = 0
        else:
            length += 1
    return total


def admissible_first(a):
    for tail in combinations(range(2, 20), a - 1):
        row = (0, *tail)
        if any(x + 1 == y for x, y in zip(row, tail)):
            continue
        if all(row <= tuple(sorted(move(row, -i))) for i in tail):
            yield set(row)


def matching_table():
    candidates = set()
    for a in range(20):
        for b in range(20 - a):
            c = 19 - a - b
            if max(2 * a + b, 2 * b + c, 2 * c + a) <= 21:
                candidates.add((a, b, c))
    counts = {(7, 7, 5), (7, 6, 6), (8, 5, 6)}
    assert candidates == {v[i:] + v[:i] for v in counts for i in range(3)}
    result = {}
    for a, b, c in sorted(counts):
        first = pairs = best = 0
        for I in admissible_first(a):
            first += 1
            for second in combinations(sorted(set(range(21)) - I - move(I, -1)), b):
                J = set(second)
                if J & move(J, 4):
                    continue
                pairs += 1
                banned = move(I, 10) | move(I, 5) | move(J, -8) | move(J, -4)
                best = max(best, longest_choice(banned))
        assert best < c
        result[a, b, c] = (first, pairs, best)
    return result


def trace_case():
    cols = columns()
    rows = list(other.exceptional())
    assert list(map(len, rows)) == [3] * 18 + [5]
    assert len(set().union(*rows) - {0}) == 59
    for row in rows:
        assert reduce(xor, (cols[x] for x in row)) == cols[0]
    direct = {
        tuple(sorted((x, y, x ^ y)))
        for x, y in combinations(range(1, 64), 2)
        if gold(x) ^ gold(y) == gold(x ^ y)
    }
    shifted = {
        tuple(sorted(power(2, t + 3 * i) for t in offsets))
        for i in range(21)
        for offsets in ((0, 3, 32), (1, 13, 3), (2, 17, 25))
    }
    assert len(direct) == 63 and direct == shifted
    return matching_table()


def quadric(a, sign):
    match = sign == (-1) ** a
    length = (1 << (2 * a - 1)) + sign * (1 << (a - 1))

    def singular(x):
        if not 0 < x < 1 << (2 * a + int(not match)):
            return False
        weight = 0
        if not match:
            weight, rem = divmod((x & 31).bit_count(), 2)
            if rem:
                return False
            x >>= 5
        while x:
            weight += bool(x & 3)
            x >>= 2
        return not weight % 2

    used = set()
    counts = Counter()
    for row in other.quadric(a, sign):
        assert len(row) in (3, 5) and reduce(xor, row) == 0
        for x in row:
            assert singular(x) and x not in used
            used.add(x)
        counts[len(row)] += 1
    assert len(used) == length - 1 and counts[5] == int(not match)
    return len(used)


def base_map():
    """Check that the two models of the minus-type 8-space agree."""
    phi = other._permutation()
    U = {x for x in range(512) if not (x & 31).bit_count() % 2}
    assert len(U) == 256 and U == set(phi) == set(phi.values())
    assert U == {x ^ y for x, y in phi.items()}
    assert len({power(8, i, 0x11B) for i in range(17)}) == 17
    assert power(8, 17, 0x11B) == 1
    for x in U:
        def q(z):
            bits = [(z >> 5) & 3, z >> 7]
            return ((z & 31).bit_count() // 2 + sum(map(bool, bits))) % 2

        image = reduce(xor, (c for i, c in enumerate(other._ISOMETRY) if x >> i & 1), 0)
        trace = reduce(xor, (power(image, 17 << i, 0x11B) for i in range(4)))
        assert trace == q(x) == q(phi[x]) == q(x ^ phi[x])


def determinant(b, c):
    f = Field(b)
    used = bytearray(f.q**2)
    for row in other.determinant(f, c):
        x, y, z = row
        assert z == x ^ y
        r = product(x % f.q, y // f.q, f.polynomial)
        s = product(y % f.q, x // f.q, f.polynomial)
        assert r ^ s in (0, c)
        for t in row:
            assert t and not used[t]
            used[t] = 1
    assert sum(used) == len(used) - 1


def punctured(a):
    rows = list(other.punctured(a))
    assert len(rows) == ((1 << a) - 2) // 3 - (a % 2)
    assert all(reduce(xor, row) == 1 for row in rows)
    assert len(set().union(*rows) - {0, 1}) == 3 * len(rows)


def ree():
    blocks = list(other.ree_blocks())
    assert len(blocks) == 63 and all(len(b) == 4 for b in blocks)
    assert rank(sum(1 << x for x in b) for b in blocks) == 19
    for target in range(28):
        rows = list(other.ree(target))
        assert len(rows) == 9 and set().union(*rows) == set(range(28)) - {target}


def run():
    if not __debug__:
        raise RuntimeError("run the certificates without Python optimization")
    table = trace_case()
    assert table == {
        (7, 7, 5): (246, 24, 3),
        (7, 6, 6): (246, 326, 5),
        (8, 5, 6): (99, 43, 4),
    }
    base_map()
    points = sum(quadric(a, sign) for a in range(2, 10) for sign in (1, -1) if a > 2 or sign > 0)
    for b in range(2, 10):
        determinant(b, (1 << b) - 1)
    for a in range(3, 12):
        punctured(a)
    ree()
    return table, points


if __name__ == "__main__":
    table, points = run()
    print("counts -> first sets, pairs, largest third set")
    for counts in ((7, 7, 5), (7, 6, 6), (8, 5, 6)):
        print(counts, "->", table[counts])
    print("Quadric helpers checked", points)
    print("Exceptional, quadric, punctured, determinant and Ree checks passed.")
