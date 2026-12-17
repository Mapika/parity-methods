"""Exact line counts at the three ranks d² − 1, d², d² + 1."""

import argparse
from fractions import Fraction
import json
from math import isqrt


def _prime_power(q):
    """Trial division is intended for ordinary field orders."""
    if type(q) is not int or q < 2:
        return False
    if q % 2:
        p = next((p for p in range(3, isqrt(q) + 1, 2) if q % p == 0), q)
    else:
        p = 2
    while q % p == 0:
        q //= p
    return q == 1


def counts(q, d):
    """Return vector-space ranks and line counts. A point has dimension one."""
    if not _prime_power(q):
        raise ValueError("q must be a prime power")
    if type(d) is not int or d < 2:
        raise ValueError("d must be an integer of at least two")
    full = (q ** (2 * d) - 1) // (q * q - 1)
    field = (full - 1) // (q * q) + q ** (2 * d - 3)
    below = 15 if (q, d) == (2, 3) else field
    c = Fraction(13, 16) if q == 2 else 1 - Fraction((q - 2) * (q * q - 1), q**3)
    out = {
        "q": q,
        "d": d,
        "square_rank": d * d,
        "full_spread": full,
        "max_at_rank_minus_one": below,
        "max_in_field_spread_at_rank_minus_one": field,
        "max_at_rank_plus_one": full + 1,
        "force_rank_from": below + 1,
        "sufficient_for_unique_completion_in_2d_at_square_rank": int(c * full) + 1,
    }
    if q == 2:
        out.update(
            binary_length=4**d,
            binary_quadratic_dimension_ceiling=1 + d * (d + 1),
            binary_affine_hyperplane_rank_floor=(d + 1) ** 2,
        )
    return out


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("q", type=int, help="prime power")
    parser.add_argument("d", type=int, help="square root of the reference rank")
    args = parser.parse_args()
    try:
        print(json.dumps(counts(args.q, args.d), indent=2))
    except ValueError as exc:
        parser.error(str(exc))
