"""Evaluate the classification formulas, without constructing a code matrix.

Examples:
    python -m src.repair.catalog length 64
    python -m src.repair.catalog geometry 2 10
    python -m src.repair.catalog bent 6 2
"""

import argparse
from dataclasses import asdict, dataclass
from itertools import combinations
import json

from .binary import Field
from .spectrum import counts


def dimensions(g, d):
    """All possible binary dimensions at fixed shortest-check geometry."""
    if g < 2 or d < 1:
        raise ValueError("use g >= 2 and d >= 1")
    D = g * d
    if d <= 3:
        yield 1 + D + g * d * (d - 1) // 2
    elif d % 2:
        for t in range(1, (d + 1) // 2):
            yield 1 + D + D * t
    else:
        for t in range(1, d // 2):
            partial = d == 4 or (t >= 2 and (t % 2 == 0 or d % 4 == 0))
            for u in range(D // 2 + 1) if partial else (0, D // 2):
                yield 1 + D + D * t + u


@dataclass(frozen=True)
class Parameters:
    family: str
    m: int
    k: int
    pair_count: int
    three: int
    unrestricted: int
    field_degree: int | None = None


def geometry(g, d):
    """One row per dimension, suppressing ties between equivalent parameters."""
    if g < 2 or d < 1:
        raise ValueError("use g >= 2 and d >= 1")
    m = 1 << (g * d)
    short, total = counts(g, d)
    for k in dimensions(g, d):
        yield Parameters("line geometry", m, k, (1 << (g - 1)) - 1, short, total, g)


def length(m):
    """Distinct parameter rows of the complete list (not equivalence classes)."""
    if m < 4:
        return
    D = m.bit_length() - 1
    n = m - 1
    if m == 1 << D:
        for g in range(2, D + 1):
            if D % g == 0:
                yield from geometry(g, D // g)
        if D % 2 == 0:
            for u in range(1, D // 2):
                lam = (1 << (D - u - 1)) - 1
                yield Parameters("trace projection", m, 1 + D + u, lam, n // 3, n // 3)
        if m == 64:
            yield Parameters("exceptional trace", m, 10, 3, 18, 19)
        return
    if m + 1 == 1 << (D + 1):
        a = D + 1
        value = n // 3 - a % 2
        yield Parameters("punctured affine", m, 1 + a, (m - 3) // 2, value, value)
    if m == 28:
        yield Parameters("Ree", m, 9, 1, 9, 9)
    for a in range(2, D // 2 + 2):
        for sign in (-1, 1):
            if a == 2 and sign < 0:
                continue
            if m == (1 << (2 * a - 1)) + sign * (1 << (a - 1)):
                lam = (1 << (2 * a - 3)) + sign * (1 << (a - 2)) - 1
                short = n // 3 - (sign != (-1) ** a)
                yield Parameters("quadric", m, 1 + 2 * a, lam, short, n // 3)


def _spaces(b, u):
    """Generate the binary u-spaces by reduced row echelon bases."""
    for pivots in combinations(range(b), u):
        free = [(r, j) for r, p in enumerate(pivots) for j in range(p + 1, b) if j not in pivots]
        for pattern in range(1 << len(free)):
            basis = [1 << p for p in pivots]
            for i, (r, bit) in enumerate(free):
                if pattern & (1 << i):
                    basis[r] |= 1 << bit
            space = [0]
            for x in basis:
                space.extend([y ^ x for y in space])
            yield tuple(sorted(space[1:]))


def projected_classes(b, u):
    """Count semilinear orbits. This is exhaustive in the number of subspaces."""
    if not 1 <= u <= b:
        raise ValueError("use 1 <= u <= b")
    if min(u, b - u) <= 1:
        return 1
    # Trace annihilators intertwine scalings with inverse scalings.
    u = min(u, b - u)
    field = Field(b)

    def normalize(space):
        # Scaling to put a nonzero entry at one suffices for a lexical minimum.
        conjugates = list(space)
        best = None
        for _ in range(b):
            for x in conjugates:
                scale = field.inv(x)
                current = tuple(sorted(field.mul(scale, y) for y in conjugates))
                if best is None or current < best:
                    best = current
            conjugates = [field.mul(y, y) for y in conjugates]
        return best

    # Only RREF spaces containing 1 can be the chosen representative.
    return sum(1 for s in _spaces(b, u) if s[0] == 1 and normalize(s) == s)


def bent_classes(b, u):
    return projected_classes(b, u) + int((b, u) == (3, 3))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_subparsers(dest="mode", required=True)
    by_length = modes.add_parser("length", help="distinct parameter rows at length m")
    by_length.add_argument("m", type=int)
    geo = modes.add_parser("geometry", help="dimensions for field degree g and dimension d")
    geo.add_argument("g", type=int)
    geo.add_argument("d", type=int)
    bent = modes.add_parser("bent", help="count symmetric bent codes by exhaustive subspace enumeration")
    bent.add_argument("b", type=int, help="half the binary input dimension")
    bent.add_argument("u", type=int, help="number of output bits")
    args = parser.parse_args()
    try:
        if args.mode == "bent":
            print(json.dumps({"b": args.b, "u": args.u, "classes": bent_classes(args.b, args.u)}))
        else:
            rows = geometry(args.g, args.d) if args.mode == "geometry" else length(args.m)
            print(json.dumps([asdict(r) for r in rows], indent=2))
    except ValueError as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
