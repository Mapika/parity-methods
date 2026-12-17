"""Check a finite adaptive decoder on a specified code, using only exact fractions."""

from __future__ import annotations

import argparse
from collections import defaultdict
from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import combinations
import json
from math import prod
from pathlib import Path
from typing import Union

Tree = Union[int, tuple[int, "Tree", "Tree"]]
Word = tuple[int, ...]
Terms = dict[tuple[int, ...], Q]
Distribution = tuple[tuple[Q, Tree], ...]


def number(value: object) -> Q:
    if type(value) not in (int, str, Q):
        raise ValueError("use integers or strings for exact fractions")
    return Q(value)


def sign(x: object) -> int:
    if type(x) is int and x in (-1, 1):
        return x
    raise ValueError("expected a sign, either -1 or 1")


def parse_tree(tree, n: int, depth=0, known=None) -> Tree:
    """Remove redundant queries after validating both children."""
    if type(tree) is int:
        return sign(tree)
    if depth >= 3 or not isinstance(tree, (list, tuple)) or len(tree) != 3:
        raise ValueError(
            "expected a depth-three tree with nodes [address, minus, plus]"
        )
    i, left, right = tree
    if type(i) is not int or not 0 <= i < n:
        raise ValueError(f"address {i!r} is outside the word")
    known = {} if known is None else known
    negative = parse_tree(left, n, depth + 1, {**known, i: -1})
    positive = parse_tree(right, n, depth + 1, {**known, i: 1})
    if i in known:
        return negative if known[i] < 0 else positive
    return i, negative, positive


def parse_row(row, n: int) -> Distribution:
    parsed = tuple((number(p), parse_tree(tree, n)) for p, tree in row)
    if not parsed or any(p < 0 for p, _ in parsed) or sum(p for p, _ in parsed) != 1:
        raise ValueError("tree probabilities must be nonnegative and sum to one")
    return tuple((p, tree) for p, tree in parsed if p)


def run(tree: Tree, word: Word, marks=frozenset()):
    """Return sign and addresses read. Zero indicates abort before a marked node."""
    queries = []
    while isinstance(tree, tuple):
        i, left, right = tree
        if (len(queries), i) in marks:
            return 0, tuple(queries)
        queries.append(i)
        tree = left if word[i] < 0 else right
    return tree, tuple(queries)


def nodes(tree: Tree, marks=frozenset(), path=()):
    """Unfold all reachable prefixes. Each has uniform probability 2^(-depth)."""
    if isinstance(tree, tuple):
        i, left, right = tree
        if (len(path), i) in marks:
            yield path, 0
            return
        yield path, tree
        yield from nodes(left, marks, path + ((i, -1),))
        yield from nodes(right, marks, path + ((i, 1),))
    else:
        yield path, tree


def expand(row: Distribution, limit: Q):
    """Prune sequentially. limit is the threshold on the uniform load at each depth."""
    marks = set()
    for depth in range(3):
        mass = defaultdict(Q)
        for p, tree in row:
            for path, node in nodes(tree, marks):
                if len(path) == depth and isinstance(node, tuple):
                    mass[node[0]] += p / 2**depth
        marks.update((depth, i) for i, weight in mass.items() if weight > limit)
    mean, abort = defaultdict(Q), defaultdict(Q)
    for p, tree in row:
        for path, leaf in nodes(tree, marks):
            if isinstance(leaf, tuple):
                continue
            terms = mean if leaf else abort
            factor = p * (leaf or 1) / 2 ** len(path)
            for size in range(len(path) + 1):
                for sub in combinations(path, size):
                    monomial = tuple(sorted(i for i, _ in sub))
                    terms[monomial] += factor * prod(bit for _, bit in sub)
    return (
        frozenset(marks),
        {k: v for k, v in mean.items() if v},
        {k: v for k, v in abort.items() if v},
    )


def evaluate(polynomial: Terms, word) -> Q:
    return sum((c * prod(word[i] for i in key) for key, c in polynomial.items()), Q())


def cubic(polynomial: Terms, a, b, c) -> Q:
    """Use one fixed order per triple. The telescoping identity holds in that order."""
    return sum((w * a[i] * b[j] * c[k] for (i, j, k), w in polynomial.items()), Q())


@dataclass(frozen=True)
class VerifiedRow:
    original: Distribution
    marks: frozenset
    mean: Terms
    abort: Terms
    top: Terms
    load: Q
    error: Q
    clean_abort: Q

    @property
    def mass(self):
        return sum(map(abs, self.top.values()), Q())

    @property
    def uniform_abort(self):
        return self.abort.get((), Q())


def check_row(index, row, words, delta=Q(1, 3), radius=Q(1, 2)):
    """Test one target on all clean words and check the polynomial identities."""
    n = len(words[0])
    delta, radius = number(delta), number(radius)
    if not (0 < delta <= 1 and 0 < radius <= Q(1, 2)):
        raise ValueError("need 0 < delta <= 1 and 0 < radius <= 1/2")
    if type(index) is not int or not 0 <= index < n:
        raise ValueError("invalid target")
    parsed = parse_row(row, n)
    cap = 1 / (n * delta)
    marks, mean, abort = expand(parsed, cap / radius**3)
    top = {key: c for key, c in mean.items() if len(key) == 3}
    error = load = stopped = Q()
    for word in words:
        incidence = defaultdict(Q)
        wrong = halt = Q()
        for p, tree in parsed:
            value, read = run(tree, word)
            wrong += p * (value != word[index])
            for i in read:
                incidence[i] += p
            after, _ = run(tree, word, marks)
            halt += p * (after == 0)
        error = max(error, wrong)
        stopped = max(stopped, halt)
        load = max(load, max(incidence.values(), default=Q()))
        if load > cap:
            raise ValueError(f"target {index} exceeds the clean query probability")
        if error > radius * (1 - radius):
            raise ValueError(f"target {index} exceeds the clean error bound")
        if halt != evaluate(abort, word) or halt > abort.get((), Q()) * radius**3:
            raise ArithmeticError("abort inequality failed")
        surviving = sum(p * run(tree, word, marks)[0] for p, tree in parsed)
        if evaluate(mean, word) != surviving:
            raise ArithmeticError("leaf expansion failed")
    checked = VerifiedRow(parsed, marks, mean, abort, top, load, error, stopped)
    if checked.mass + checked.uniform_abort > 1:
        raise ArithmeticError("cubic mass exceeded survival")
    return checked


def iterate(word: Word, rows: list[VerifiedRow], radius: Q, depth: int):
    """Yield corrected predictions including step zero. Check both cubic formulas."""
    radius = number(radius)
    if type(depth) is not int or depth < 0 or len(rows) != len(word):
        raise ValueError("invalid depth or row count")
    if not 0 < radius <= Q(1, 2):
        raise ValueError("need 0 < radius <= 1/2")
    d = 1 - radius + radius**2
    means = [evaluate(row.mean, word) for row in rows]
    lower = [v - cubic(r.top, word, word, word) for v, r in zip(means, rows)]
    v = tuple(map(Q, word))
    yield v
    for _ in range(depth):
        e = tuple(x - y for x, y in zip(word, v))
        nxt = []
        for i, r in enumerate(rows):
            value = (means[i] - cubic(r.top, e, e, e)) / d
            terms = (
                lower[i]
                + cubic(r.top, v, word, word)
                + cubic(r.top, e, v, word)
                + cubic(r.top, e, e, v)
            )
            if value * d != terms or abs(word[i] - value) > radius:
                raise ArithmeticError("residual identity or bound failed")
            nxt.append(value)
        v = tuple(nxt)
        yield v


def verify(data, depth: int):
    """Return an exact, JSON-compatible finite report for the supplied code."""
    if not data["words"]:
        raise ValueError("at least one word required")
    words = [tuple(sign(x) for x in word) for word in data["words"]]
    n = len(words[0])
    if not n or any(len(word) != n for word in words) or len(data["rows"]) != n:
        raise ValueError(
            "expected constant positive word length and one row per target"
        )
    if len(set(words)) != len(words):
        raise ValueError("repeated word")
    radius, delta = number(data.get("radius", "1/2")), number(data["delta"])
    rows = [
        check_row(i, row, words, delta, radius) for i, row in enumerate(data["rows"])
    ]
    if type(depth) is not int or depth < 0:
        raise ValueError("depth must be a nonnegative integer")
    worst = [Q()] * (depth + 1)
    for word in words:
        for j, v in enumerate(iterate(word, rows, radius, depth)):
            worst[j] = max(worst[j], max(abs(x - y) for x, y in zip(word, v)))
    return {
        "length": n,
        "words": len(words),
        "delta": str(delta),
        "radius": str(radius),
        "maximum_clean_load": str(max(r.load for r in rows)),
        "maximum_clean_error": str(max(r.error for r in rows)),
        "maximum_clean_abort": str(max(r.clean_abort for r in rows)),
        "maximum_uniform_abort": str(max(r.uniform_abort for r in rows)),
        "maximum_cubic_mass": str(max(r.mass for r in rows)),
        "maximum_prediction_errors": list(map(str, worst)),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    parser.add_argument(
        "--depth", type=int, default=4, help="exact rational recursion steps"
    )
    args = parser.parse_args()
    try:
        report = verify(json.loads(args.input.read_text()), args.depth)
    except (ValueError, KeyError, TypeError, ZeroDivisionError, OSError) as exc:
        parser.error(str(exc))
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
