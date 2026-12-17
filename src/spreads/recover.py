"""Recover the missing binary lines when every point has exactly one choice."""

import argparse
import json
from pathlib import Path

from .binary import Span
from .bounds import counts


def recover(data):
    if not isinstance(data, dict) or set(data) != {"n", "triples"}:
        raise ValueError("use an object with n and triples")
    n, triples = data["n"], data["triples"]
    if type(n) is not int or n < 4 or n % 2:
        raise ValueError("n must be an even vector dimension of at least four")
    if not isinstance(triples, list):
        raise ValueError("triples must be a list of three-entry lists")
    s = Span(triples, n)
    limits = counts(2, n // 2)
    cutoff = limits["sufficient_for_unique_completion_in_2d_at_square_rank"]
    result = {
        "n": n,
        "given_lines": len(triples),
        "plucker_rank": s.rank,
        "dimension_with_listed_repairs": 1 + n + n * (n - 1) // 2 - s.rank,
        "satisfies_completion_theorem": s.rank == limits["square_rank"]
        and len(triples) >= cutoff,
    }
    try:
        extra = s.complete()
    except ValueError as exc:
        result.update(unique_line_at_every_point=False, obstruction=str(exc))
    else:
        result.update(unique_line_at_every_point=True, missing_triples=extra)
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    try:
        print(
            json.dumps(
                recover(json.loads(parser.parse_args().input.read_text())), indent=2
            )
        )
    except (ValueError, OSError) as exc:
        parser.error(str(exc))
