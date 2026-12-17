"""Replay finite witnesses, conditional seed laws and tensor moments."""

from pathlib import Path
import json

from .cases import (
    accepted_seeds,
    evaluate_grid,
    grid_check,
    hypergeom_check,
    pool_check,
    score_checks,
    tree_checks,
)
from src.odd.bounds import urn


def main():
    report = list(evaluate_grid())
    ref = json.loads(Path(__file__).with_name("witnesses.json").read_text())
    assert report == ref
    for row in report:
        print(row["parameters"], row["upper"])
    print("Pre-calibration probabilities:", *map(str, accepted_seeds()[1]))
    print("Stade grid identities:", sum(grid_check(d) for d in (1, 2)))
    print(
        "Ordered moment products:",
        sum(pool_check(*args) for args in ((2, 3, 3), (3, 2, 3), (4, 2, 2))),
    )
    print("Signed tree paths:", tree_checks())
    print("Shift divergences:", score_checks())
    count = 0
    for n in range(1, 13):
        for r in range(1, n + 1, 2):
            for a in range(n // 2 + 1):
                assert urn(n, r, a) == hypergeom_check(n, r, a)
                count += 1
    print("Two-urn decisions:", count)


if __name__ == "__main__":
    main()
