"""Exact random-column sums on the binary line lift over Q = 2^g.

The state of the syndrome matrix is its rank and whether it is alternating.
The parity equals the number of summands modulo two. No column enumeration
or concrete realization of the field is needed.
"""

import argparse
from dataclasses import dataclass
from fractions import Fraction
from math import fsum, log2


def check(g, d):
    if g < 1 or d < 1:
        raise ValueError("use positive g and d")


def classes(g, d):
    """Cardinalities of congruence classes, indexed by (rank, alternating)."""
    check(g, d)
    n = 1 << (g * d)
    size = {(0, True): 1}
    count = 1
    for r in range(1, d + 1):
        m = 1 << (g * (r - 1))
        nonalt, rem = divmod(count * (n - m), m)
        assert not rem
        size[r, False] = nonalt
        count = nonalt
        if not r % 2:
            alt, rem = divmod(nonalt, (m << g) - 1)
            assert not rem
            size[r, True] = alt
            count += alt
    assert sum(size.values()) == 1 << (g * d * (d + 1) // 2)
    return size


def edges(g, d, state):
    """Number of choices of x taking M to each class via M + xx^T."""
    check(g, d)
    r, alt = state
    if not (0 <= r <= d) or (alt and r % 2) or (not alt and r == 0):
        raise ValueError("invalid rank or type for this dimension")
    inside = 1 << (g * r)
    result = {}
    if r < d:
        result[r + 1, False] = (1 << (g * d)) - inside
    if alt:
        result[state] = 1
        if r:
            result[r, False] = inside - 1
    else:
        down = inside >> g
        if r > 1:
            result[r - 1, False] = down - r % 2
        result[r - r % 2, True] = 1
        result[state] = inside - down - (1 - r % 2)
    return result


def distance(state, parity):
    """Shortest weight of a given parity at this matrix class."""
    r, alt = state
    base = r + int(alt and r > 0)
    return base + (base % 2 != parity)


def coset_weights(g, d):
    """Number of syndromes of each shortest weight."""
    sizes = classes(g, d)
    counts = [0] * (d + 2 + (d % 2 == 0))
    for state, cardinality in sizes.items():
        for p in (0, 1):
            counts[distance(state, p)] += cardinality
    return counts


@dataclass(frozen=True)
class Step:
    index: int
    mass: int
    paths: dict
    support: int
    bits: float
    tau: Fraction
    missing: Fraction


def steps(g, d, stop):
    """Per-matrix integer path counts, exact chi-square, rounded entropy.

    Each returned step uses the distribution before one new summand. The
    statistic tau uses that distribution and the next one.
    """
    if stop < 0:
        raise ValueError("use a nonnegative last step")
    size = classes(g, d)
    adj = {u: edges(g, d, u) for u in size}
    n = 1 << (g * d)
    population = sum(size.values())
    paths = {u: int(u == (0, True)) for u in size}
    mass = 1
    for i in range(stop + 1):
        nxt = {u: sum(m * paths[v] for v, m in row.items()) for u, row in adj.items()}
        assert sum(size[u] * x for u, x in nxt.items()) == mass * n
        support = sum(size[u] for u, x in paths.items() if x)
        entropy = i * g * d - fsum(
            (size[u] * x / mass) * log2(x) for u, x in paths.items() if x
        )
        energy = sum(
            Fraction(size[u] * sum(m * paths[v] ** 2 for v, m in row.items()), nxt[u])
            for u, row in adj.items()
            if nxt[u]
        )
        tau = energy / mass - 1
        yield Step(
            i,
            mass,
            paths,
            support,
            entropy,
            tau,
            Fraction(population - support, population),
        )
        mass *= n
        paths = nxt


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("-g", type=int, default=2)
    parser.add_argument("-d", type=int, required=True)
    parser.add_argument("--steps", type=int)
    parser.add_argument("--weights", action="store_true")
    args = parser.parse_args()
    g, d = args.g, args.d
    try:
        check(g, d)
        print(
            f"length=2^{g * d} dimension={1 + g * d * (d + 1) // 2} radius={d + 1 + (d % 2 == 0)}"
        )
        if args.weights:
            for i, count in enumerate(coset_weights(g, d)):
                print(i, count)
            return
        print("r   entropy_bits    tau                 missing_fraction")
        stop = args.steps if args.steps is not None else d + 4
        for row in steps(g, d, stop):
            print(
                f"{row.index:2d}  {row.bits:13.8f}  {float(row.tau):18.11g}  {float(row.missing):.9g}"
            )
    except ValueError as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
