"""A small exact two-server protocol that produces real path collisions.

Delete masks 0 and 1 from the ordinary parity scheme. The two partners
of the deleted masks can be matched to each other, since one reply then
equals the requested bit. All bit and query indices here start at zero.
"""

from __future__ import annotations

import argparse
import json
from math import log2


def side(mask: int) -> int:
    return mask.bit_count() & 1


def partner(mask: int, index: int) -> int:
    """Partner for one record. This is a fixed-point-free involution."""
    if mask < 2 or index < 0:
        raise ValueError("use a retained mask and a nonnegative index")
    normal = mask ^ (1 << index)
    return normal if normal >= 2 else mask ^ 1


def pair(k: int, index: int, seed: int) -> tuple[int, int]:
    """A uniform seed in 1,...,2^(k-1)-1 makes each side perfectly private."""
    if k < 2 or not (0 <= index < k) or not (1 <= seed < 1 << (k - 1)):
        raise ValueError("invalid database length, index or seed")
    even = (seed << 1) | side(seed)
    return even, partner(even, index)


def answer(database: int, query: int) -> int:
    return side(database & query)


def decode(index: int, queries: tuple[int, int], answers: tuple[int, int]) -> int:
    u, v = queries
    if u ^ v == 1 << index:
        return answers[0] ^ answers[1]
    if v == 1 << index:
        return answers[1]
    raise ValueError("queries do not recover this target")


def costs(k: int) -> dict:
    if k < 2:
        raise ValueError("at least two records required")
    support = (1 << (k - 1)) - 1
    return dict(
        records=k,
        queries_per_side=support,
        entropy_bits=log2(support),
        entropy_lower_bound_bits=k - 3 + 2.0 ** (2 - k),
        width_bits=(support - 1).bit_length(),
        fixed_width_lower_bound_bits=k - 2,
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("k", type=int)
    args = parser.parse_args()
    print(json.dumps(costs(args.k), indent=2))
