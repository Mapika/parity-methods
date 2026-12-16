"""Finite witnesses outside the line cases of the classification.

All rows use the target 0 except in the punctured case (target 1).
For convenience, every five-set, if needed, is emitted last. Omitting
it gives an optimal packing at locality three in these families.
"""

from functools import lru_cache

from .binary import Field, convert, line_count, partial_line


def punctured(a):
    """Use labels 1..2^a-1, with the requested bit at 1."""
    if a < 3:
        raise ValueError("use a >= 3")
    hole = (1, 2, 4, 7) if a % 2 else ()
    for i in range(line_count(a)):
        row = partial_line(a, hole, i)
        if 1 not in row:
            yield tuple(x ^ 1 for x in row)


def determinant(field, c):
    """Repairs for every trace coefficient space orthogonal to c != 0.

    Store (x,y) as x + q*y. The two axes and the nonzero product
    fibers give free orbits under the norm-one diagonal action.
    """
    if not 0 < c < field.q:
        raise ValueError("choose a nonzero element perpendicular to the coefficients")
    b = field.g
    if not b % 2:
        for i in range(line_count(b)):
            triple = partial_line(b, (), i)
            for w in (1, *(field.q + x for x in range(field.q))):
                yield tuple(field.vec(t, w) for t in triple)
        return
    m = field.mul

    def seeds():
        yield (1, 0), (2, 1), (3, 1)
        yield (0, 1), (1, 4), (1, 5)
        for i in range(line_count(b)):
            yield tuple((field.root(t),) * 2 for t in partial_line(b, (2, 3, 4, 5), i))

    for row in seeds():
        for s in range(1, field.q):
            left, right = m(c, s), field.inv(s)
            yield tuple(m(x, left) | (m(y, right) << b) for x, y in row)


def exceptional():
    """Exceptional trace code on GF(64), polynomial X^6+X+1."""
    f = Field(6, 0x43)
    starts = ((0, 2, 6, 8, 11, 14, 19), (3, 4, 9, 15, 16, 17), (2, 4, 6, 14, 15))
    for offsets, indices in zip(((0, 3, 32), (1, 13, 3), (2, 17, 25)), starts):
        for i in indices:
            yield tuple(f.power(2, 3 * i + t) for t in offsets)
    yield tuple(f.power(2, i) for i in (17, 19, 34, 39, 53))


def ree_blocks():
    """The 28 points are conjugate pairs in GF(64) outside GF(8).

    Indices 0..27 are ordered by the smaller of x and x^8. For each
    center in the base projective line, move it to infinity and group
    the pairs by their trace. This gives the 63 blocks of the Ree unital.
    """
    f = Field(6, 0x43)
    points = [x for x in range(64) if x < f.power(x, 8)]
    centers = [x for x in range(64) if x == f.power(x, 8)]
    for center in [None, *centers]:
        blocks = {}
        for i, x in enumerate(points):
            y = x if center is None else f.inv(x ^ center)
            blocks.setdefault(y ^ f.power(y, 8), []).append(i)
        yield from map(tuple, blocks.values())


def ree(target=0):
    if not 0 <= target < 28:
        raise ValueError("use a target in 0..27")
    for block in ree_blocks():
        if target in block:
            yield tuple(x for x in block if x != target)


# In the low five positions take the even subspace. The remaining
# positions are pairs of bits representing the successive GF(4) digits.
_BASE = {3: "023045 02504c", 4: "023045 02508a 04310c 06518a 08313d 0cf112 0ef177"}
_ISOMETRY = tuple(bytes.fromhex("01 20 27 2a 2c 0e e3 17 47"))
_SEEDS = "033a 0536 c209 3a19 1927 098d e405 0cba 0db7 e214 bbb6 b70c 1638 d20d bf16"


def _rotate(x):
    return (x & ~31) | ((x << 1) & 31) | ((x >> 4) & 1)


def _small_quadric(a):
    for pair in _BASE[a].split():
        x, y = int(pair[:3], 16), int(pair[3:], 16)
        for _ in range(5):
            yield x, y, x ^ y
            x, y = _rotate(x), _rotate(y)
    if a == 4:
        f = Field(2)
        for i in range(1, 4):
            yield tuple((x << 5) | (f.mul(i, x) << 7) for x in range(1, 4))


@lru_cache(maxsize=1)
def _permutation():
    """Transport the order-17 certificate to the packed even-weight model."""
    f = Field(8, 0x11B)
    to_bits = {convert(_ISOMETRY, x): x for x in range(512) if not (x & 31).bit_count() % 2}
    phi = {0: 0}
    for pair in _SEEDS.split():
        x, y = bytes.fromhex(pair)
        for _ in range(17):
            phi[to_bits[x]] = to_bits[y]
            x, y = f.mul(x, 8), f.mul(y, 8)
    return phi


def _norm_parity(x):
    parity = 0
    while x:
        parity ^= int(bool(x & 3))
        x >>= 2
    return parity


def _lines(d):
    f = Field(2)
    for i in range(d):
        for x in range(4**i, 2 * 4**i):
            yield x, f.vec(2, x), f.vec(3, x)


def quadric(a, sign):
    """Repairs on nonzero singular vectors of either allowed sign.

    For sign (-1)^a, use a packed GF(4) vector. Otherwise use five
    low bits of even weight and a-2 packed GF(4) digits above them.
    """
    if sign not in (-1, 1) or a < 2 or (a == 2 and sign != 1):
        raise ValueError("use a >= 3, sign = +/-1, or a = 2, sign = +1")
    if sign == (-1) ** a:
        for row in _lines(a):
            if not _norm_parity(row[0]):
                yield row
        return
    yield from _small_quadric(min(a, 4))
    if a > 4:
        levels = [[], []]
        for x, y in _permutation().items():
            bit = ((x & 31).bit_count() // 2 + _norm_parity(x >> 5)) % 2
            levels[bit].append((x, y, x ^ y))
        for tags in _lines(a - 4):
            for row in levels[_norm_parity(tags[0])]:
                yield tuple(x | (t << 9) for x, t in zip(row, tags))
    yield 15, 23, 27, 29, 30
