"""Exact depth-three tree enumeration and reproducible matrix diagnostics."""

import argparse
from collections import Counter
from fractions import Fraction as Q
from itertools import product
import json
from math import prod
from pathlib import Path

from src.testing.decoder import evaluate, expand, run, verify
from .cases import endpoint, multiplexer, nonlinear
from .matrices import check_matrices


def trees(menu):
    yield -1
    yield 1
    for i in menu:
        subtrees = tuple(trees([a for a in menu if a != i]))
        for left, right in product(subtrees, repeat=2):
            yield i, left, right


def all_menus():
    words = list(product((-1, 1), repeat=3))
    full = (0, 1, 2)
    counts = Counter()
    for tree in trees(full):
        answers = [run(tree, z)[0] for z in words]
        marks, terms, abort = expand(((Q(1), tree),), Q(1))
        if marks or abort or [evaluate(terms, z) for z in words] != answers:
            raise ArithmeticError(f"leaf predictions disagree for {tree}")
        coefficient = Q(sum(a * prod(z) for z, a in zip(words, answers)), 8)
        if terms.get(full, Q()) != coefficient:
            raise ArithmeticError(f"cubic coefficient disagrees for {tree}")
        if abs(coefficient) == 1 and len(terms) != 1:
            raise ArithmeticError("saturated coefficient with lower-order terms")
        counts[str(abs(coefficient))] += 1
    return {
        "trees": counts.total(),
        "leaf_checks": counts.total() * 8,
        "absolute_cubic_coefficients": dict(counts),
    }


def results():
    return {
        "menu": all_menus(),
        "two_groups": verify(endpoint(), 5),
        "multiplexer": verify(multiplexer(), 5),
        "rare_branch": verify(nonlinear(), 4),
        "matrix_diagnostics": check_matrices(),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--write", action="store_true", help="replace the saved reference"
    )
    args = parser.parse_args()
    path = Path(__file__).parent / "reference" / "checks.json"
    data = results()
    if args.write:
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(json.dumps(data, sort_keys=True, indent=2) + "\n")
    elif json.loads(path.read_text()) != data:
        raise SystemExit("Local correction replay differs from saved results.")
    print(data["menu"])
    print(data["matrix_diagnostics"])
    print("All clean-word checks passed.")


if __name__ == "__main__":
    main()
