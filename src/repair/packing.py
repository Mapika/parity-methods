"""Optimal disjoint XOR repairs on the affine GF(8) construction.

The low three bits are the first field coordinate. A record is a triple
or a five-tuple of helpers. For a five-tuple (x,y,b,c,d) at target j, the
two listed checks are (j,x,y,a) and (a,b,c,d), with a = j XOR x XOR y.
Indexing any one repair uses only the templates in dimensions at most four.
"""

import argparse
from functools import cache
import json


def product(a, b):
    """GF(8) in the basis 1, α, α² with α³ = α + 1."""
    if not (0 <= a < 8 and 0 <= b < 8):
        raise ValueError("use three-bit field elements")
    v = 0
    while b:
        if b & 1:
            v ^= a
        a = (a << 1) ^ (11 if a & 4 else 0)
        b >>= 1
    return v


MUL = tuple(tuple(product(i, j) for j in range(8)) for i in range(8))
INV = (0,) + tuple(row.index(1) for row in MUL[1:])


def scale(c, x):
    """Apply one scalar to a vector encoded in groups of three bits."""
    if not 0 <= c < 8 or x < 0:
        raise ValueError("use a three-bit scalar and a nonnegative vector")
    a = out = 0
    row = MUL[c]
    while x:
        out |= row[x & 7] << a
        x >>= 3
        a += 3
    return out


def linear(columns, x):
    """Apply a matrix whose columns are packed vectors."""
    y = 0
    for v in columns:
        y ^= scale(x & 7, v)
        x >>= 3
    return y


def orbit(rows, matrix, order):
    for _ in range(order):
        yield from rows
        rows = [tuple(linear(matrix, x) for x in row) for row in rows]


def plane(u, v, w):
    """True for three different nonzero points of a ray whose XOR is zero."""
    return u != 0 and v != 0 and w != 0 and u ^ v == w and same_ray(u, v)


def same_ray(x, y):
    if not x or not y:
        return False
    i = (((x & -x).bit_length() - 1) // 3) * 3
    c = MUL[(y >> i) & 7][INV[(x >> i) & 7]]
    return scale(c, x) == y


def listed_checks(target, helpers):
    """Return one or two weight-four checks witnessing an individual repair."""
    if len(helpers) == 3:
        return [(target, *helpers)]
    x, y, b, c, d = helpers
    a = target ^ x ^ y
    return [(target, x, y, a), (a, b, c, d)]


def check_row(row):
    x, a, b, c = row
    return plane(x ^ a, x ^ b, x ^ c)


def base_three():
    fixed = [
        (64, 128, 392, 144, 472),
        (136, 376, 320, 280, 424),
        (72, 288, 480, 240, 120),
        (400, 344, 464, 104, 368),
        (304, 248, 384, 160, 232),
        (192, 256, 448),
        (1, 3, 13, 35, 44),
        (11, 22, 9, 42, 62),
        (4, 6, 25, 47, 52),
        (30, 55, 23, 26, 36),
        (53, 57, 18, 37, 59),
        (2, 5, 7),
    ]
    seeds = [
        (220, 367, 96, 492, 63),
        (126, 175, 40, 386, 379),
        (476, 269, 331, 293, 191),
        (419, 478, 333, 469, 229),
        (394, 355, 450, 85, 382),
        (330, 286, 426, 315, 197),
        (170, 373, 484, 453, 510),
    ]
    for w in [9, 65, 72] + [9 + 64 * t for t in range(1, 8)]:
        seeds.append(tuple(scale(c, w) for c in (3, 5, 6)))
    return fixed + list(orbit(seeds, (2, 3 * 8, 7 * 64), 7))


def base_four():
    seeds = [
        (244, 335, 1779, 2723, 3563),
        (1952, 2680, 947, 2602, 1089),
        (94, 355, 1783, 1472, 522),
        (3515, 2895, 1296, 943, 75),
    ]
    u = 1
    for _ in range(5):
        seeds.append((u, scale(2, u), scale(3, u)))
        u = linear((8, 64, 512, 1226), u)
    return list(orbit(seeds, (2138, 1331, 12, 96), 117))


def number(d):
    """Maximum number of disjoint repairs using any dual checks."""
    if d < 1:
        raise ValueError("the dimension must be positive")
    return 9 * (8**d - 1) // 35 - int(d % 4 == 2)


@cache
def template(d):
    if d == 1:
        rows = [(1, 2, 3)]
    elif d == 2:
        rows = [r for r in base_three() if max(r) < 64] + [
            (8, 16, 21, 38, 43),
            (24, 32, 56),
        ]
    elif d == 3:
        rows = base_three()
    elif d == 4:
        rows = base_four()
    else:
        raise ValueError("a base template needs dimension 1 through 4")
    return tuple(rows)


@cache
def coordinate(x, c):
    return linear(tuple((c >> (3 * i)) & 7 for i in range(4)), x)


@cache
def functional(row):
    """The first linear form avoiding all points in this template row."""
    return next(c for c in range(1, 4096) if all(coordinate(x, c) for x in row))


@cache
def directory(d):
    return {x: i for i, row in enumerate(template(d)) for x in row}


def validate(d, j):
    if d < 1 or j < 0 or j >= 8**d:
        raise ValueError("use d ≥ 1 and a zero-based target below 8^d")


def repair(d, j, index):
    """Zero-based random access to the optimal packing at target j."""
    validate(d, j)
    if index < 0 or index >= number(d):
        raise IndexError("repair index outside the packing")
    shift = 0
    while d > 4:
        d -= 4
        chunk = number(4) << (3 * d)
        if index < chunk:
            i, t = divmod(index, 1 << (3 * d))
            row = template(4)[i]
            c = functional(row)
            return tuple(
                j ^ ((x | (scale(coordinate(x, c), t) << 12)) << shift) for x in row
            )
        index -= chunk
        shift += 12
    return tuple(j ^ (x << shift) for x in template(d)[index])


def lookup(d, j, helper):
    """Return the index using this helper, or None for an unused point."""
    validate(d, j)
    if not 0 <= helper < 8**d:
        raise ValueError("helper outside the code")
    x = helper ^ j
    offset = 0
    while d > 4:
        d -= 4
        if x & 4095:
            u = x & 4095
            i = directory(4)[u]
            c = coordinate(u, functional(template(4)[i]))
            return offset + (i << (3 * d)) + scale(INV[c], x >> 12)
        x >>= 12
        offset += number(4) << (3 * d)
    slot = directory(d).get(x)
    return None if slot is None else slot + offset


def local_triple(d, j, i):
    """One repair per GF(8) ray. This is optimal at locality three or four."""
    validate(d, j)
    if not 0 <= i < (8**d - 1) // 7:
        raise IndexError("ray index outside the packing")
    while i >= 8 ** (d - 1):
        i -= 8 ** (d - 1)
        d -= 1
    u = i + 8 ** (d - 1)
    return tuple(j ^ scale(c, u) for c in (1, 2, 3))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--dimension", "-d", type=int, required=True)
    parser.add_argument("--target", "-j", type=int, default=0)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--index", type=int, help="read a repair in the optimal family")
    group.add_argument("--helper", type=int, help="look up a coordinate in that family")
    group.add_argument(
        "--ray", type=int, help="read a repair from the locality-three family"
    )
    args = parser.parse_args()
    d, j = args.dimension, args.target
    try:
        validate(d, j)
        n = 8**d - 1
        data = {
            "dimension": d,
            "length": n + 1,
            "target": j,
            "fractional": {"numerator": n, "denominator": 3},
            "locality_3": n // 7,
            "locality_4": n // 7,
            "unrestricted": number(d),
            "locality_5": number(d),
        }
        index = args.index
        helpers = None
        if args.helper is not None:
            index = lookup(d, j, args.helper)
            data["index"] = index
        if index is not None:
            helpers = repair(d, j, index)
            data["index"] = index
        if args.ray is not None:
            data["ray"] = args.ray
            helpers = local_triple(d, j, args.ray)
        if helpers:
            data["helpers"] = helpers
            data["checks"] = listed_checks(j, helpers)
        print(json.dumps(data, indent=2))
    except (ValueError, IndexError) as err:
        parser.error(str(err))


if __name__ == "__main__":
    main()
