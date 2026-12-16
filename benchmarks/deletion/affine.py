"""Generate family C and verify its low-order log coefficients by classifying words."""

import argparse
import hashlib
import itertools
import json
import math
import random
import sys
from collections import Counter
from fractions import Fraction
from pathlib import Path

from cases import refine
from makecase import encode

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "src/deletion"))
from certify import System, active_derivative, decimal_outward, tail  # noqa: E402

REFERENCE = Path(__file__).parent / "reference/affine-12.json"
Q = Fraction(187, 1000)
DENOMINATOR = 10**8
ORDER = 12


def make(p=17, seed=16122026):
    assert p >= 3 and all(p % d for d in range(2, math.isqrt(p) + 1))
    rng = random.Random(seed)
    side = p * p
    edges = [
        (p * x + (s * x + b) % p, side + p * s + b)
        for s in range(p)
        for b in range(p)
        for x in range(p)
    ]
    assert len(set(edges)) == p**3
    assert set(Counter(u for pair in edges for u in pair).values()) == {p}
    # Two distinct points never share two selected lines.
    point_pairs = set()
    for i in range(0, len(edges), p):
        points = sorted(u for u, v in edges[i : i + p])
        for a, b in itertools.combinations(points, 2):
            assert (a, b) not in point_pairs
            point_pairs.add((a, b))
    h = 6 * side
    m = h + len(edges)
    omitted = []
    for _ in range(2 * side):
        choices = [j % 3 for j in range(p)]
        rng.shuffle(choices)
        omitted.append(choices)
    rows = []
    for i, (u, v) in enumerate(edges):
        row = [h + i]
        for j in (u, v):
            skip = omitted[j].pop()
            row.extend(3 * j + k for k in range(3) if k != skip)
        rows.append(row)
    perm = rng.sample(range(m), m)
    rng.shuffle(rows)
    rows = [[perm[j] for j in row] for row in rows]
    weights = rng.sample(range(3_500_000, 3_700_001), m)
    return rows, weights, perm


def verify(rows, w, perm):
    p = 17
    h = 6 * p * p
    n = p**3
    m = n + h
    assert len(rows) == n and len(w) == m == len(set(w))
    checks = [set() for _ in w]
    for i, row in enumerate(rows):
        assert len(row) == len(set(row)) == 5
        for j in row:
            checks[j].add(i)
    assert len({frozenset(s) for s in checks}) == len(w)
    assert set(len(checks[j]) for j in perm[:h]) == {11, 12}
    assert sorted(next(iter(checks[j])) for j in perm[h:]) == list(range(n))
    for j in range(0, h, 3):
        a, b, c = perm[j : j + 3]
        assert not (checks[a] ^ checks[b] ^ checks[c])
    assert 4 * 6 * n > 4 * (4 * n + 5 * h)  # c > 4
    assert 5**2 * 12 > 6**2 * 5
    assert 100**2 * min(w) ** 2 * 6**2 * 5 > 46**2 * 10**16
    assert refine(rows, m) == 7
    return checks


def combinatorial_check(rows, w, perm, checks):
    """Use only the small-weight words, independently of both series recursions."""
    hubs, private = perm[:1734], set(perm[1734:])
    private_per_row = []
    for row in rows:
        (bit,) = private.intersection(row)
        private_per_row.append(bit)
    triples = [math.prod(w[j] for j in hubs[i : i + 3]) for i in range(0, len(hubs), 3)]
    result = [0] * 12
    for k in range(1, 5):
        result[3 * k - 1] = (-1) ** (k + 1) * 3 * sum(v**k for v in triples)
    # A single bit in a triple of degree 11 forces exactly 11 private bits.
    result[11] += 12 * sum(
        w[x] * math.prod(w[private_per_row[j]] for j in checks[x])
        for x in hubs
        if len(checks[x]) == 11
    )
    return result


def report(rows, weights, perm, *, replay=False):
    checks = verify(rows, weights, perm)
    # The low-weight classification alone supplies the first twelve coefficients.
    co = combinatorial_check(rows, weights, perm, checks)
    if replay:
        assert active_derivative(rows, weights, ORDER, timeout=None) == co
    system = System(rows, weights, DENOMINATOR)
    activity, packed = system.budgets(Q)
    assert packed <= activity < len(weights)
    estimate = sum(Fraction(c, d * DENOMINATOR**d) for d, c in enumerate(co, 1))
    error = tail(packed, Q, ORDER)
    return {
        "order": ORDER,
        "checks": len(rows),
        "variables": len(weights),
        "denominator": DENOMINATOR,
        "min_numerator": min(weights),
        "max_numerator": max(weights),
        "input_sha256": hashlib.sha256(
            encode(rows, weights, ORDER).encode()
        ).hexdigest(),
        "coefficients": co,
        "q": str(Q),
        "estimate": str(estimate),
        "activity_budget": str(activity),
        "packing_budget_upper": str(packed),
        "degree_error": str(tail(len(weights), Q, ORDER)),
        "packing_error": str(error),
        "lower": decimal_outward(estimate - error, 16),
        "upper": decimal_outward(estimate + error, 16, upper=True),
    }


def main():
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument(
        "--replay", action="store_true", help="also check the GMP recursion"
    )
    mode.add_argument(
        "--input", action="store_true", help="write the counting CLI input to stdout"
    )
    mode.add_argument(
        "--report", action="store_true", help="write the computed report to stdout"
    )
    options = parser.parse_args()
    rows, weights, perm = make()
    if options.input:
        print(
            json.dumps(
                {"rows": rows, "activities": [f"{x}/{DENOMINATOR}" for x in weights]}
            )
        )
        return
    record = report(rows, weights, perm, replay=options.replay)
    if options.report:
        print(json.dumps(record, indent=2))
        return
    assert record == json.loads(REFERENCE.read_text())
    print("C, 6647 variables, exact coefficients 1–12 agree with the reference")
    if options.replay:
        print("GMP deletion also agrees with the direct classification")
    print(record["lower"], "<= log W <=", record["upper"])


if __name__ == "__main__":
    main()
