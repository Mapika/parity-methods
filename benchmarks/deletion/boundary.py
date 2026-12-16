"""Reproduce the two saturated families and compare seeded draws with exact sums."""

import argparse
import itertools
import math
import json
import random
import sys
from collections import Counter
from fractions import Fraction as F
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
REFERENCE = Path(__file__).with_name("reference") / "boundary.json"
sys.path.insert(0, str(ROOT / "src/deletion"))
from certify import System, decimal_outward, enumerate_polynomial  # noqa: E402
from draw import Deletion, add_angle, remove_angle  # noqa: E402
from randomized import log_enclosure, log_estimate  # noqa: E402

SEED = 16122026
CASES = [("simplex", 9, 10000), ("dense", 48, 25000), ("dense", 96, 100000)]


def saturated(width):
    """Two high weights, a full column, and width-3 light columns per row."""
    light = F(1, 32 * (width - 4))
    high = F(3, 8)
    tangent = add_angle(high, high)
    for _ in range(width - 4):
        tangent = add_angle(tangent, light)
    full = remove_angle(F(1), tangent)
    assert light < full < high and add_angle(tangent, full) == 1
    return light, high, full


def dense(n):
    """K_n plus one full support. Disjoint heavy triangles have negative sign."""
    if n < 6 or n % 6:
        raise ValueError("dense size must be a positive multiple of six")
    light, high, full = saturated(n)
    rows, weights = [[] for _ in range(n)], []
    for i, j in itertools.combinations(range(n), 2):
        rows[i].append(len(weights))
        rows[j].append(len(weights))
        weights.append(-high if i // 3 == j // 3 else light)
    for row in rows:
        row.append(len(weights))
    weights.append(full)
    return rows, weights


def dense_value(n):
    """Independent spin sum grouped only by the number of negative spins."""
    light, high, full = saturated(n)
    # First give all edges the light activity. Within a triangle correct
    # either three agreements or one agreement and two disagreements.
    same, opposite = (1 - high) / (1 + light), (1 + high) / (1 - light)
    a, b = same**3, 3 * same * opposite**2
    coefficients = [1]
    for _ in range(n // 3):
        new = [0] * (len(coefficients) + 3)
        for k, v in enumerate((a, b, b, a)):
            for j, u in enumerate(coefficients):
                new[j + k] += u * v
        coefficients = new
    total = F(0)
    for k, p in enumerate(coefficients):
        different = k * (n - k)
        equal = n * (n - 1) // 2 - different
        total += (
            p * (1 + light) ** equal * (1 - light) ** different * (1 + full * (-1) ** k)
        )
    return total / (1 << n)


def simplex(n):
    """All nonzero binary columns. Two high entries per row as in dense."""
    if n < 6 or n % 3:
        raise ValueError("simplex size must be a multiple of three of at least six")
    width = 1 << (n - 1)
    light, high, full = saturated(width)
    heavy = {edge << i for i in range(0, n, 3) for edge in (3, 5, 6)}
    masks = range(1, 2 * width)
    rows = [[mask - 1 for mask in masks if mask >> i & 1] for i in range(n)]
    weights = [
        high if mask in heavy else full if mask == 2 * width - 1 else light
        for mask in masks
    ]
    return rows, weights


def spin_value(rows, weights):
    """A second independent calculation, enumerating all row-spin settings."""
    masks = [sum(1 << j for j in row) for row in rows]
    hist = Counter()
    for signs in range(1 << len(rows)):
        flipped = 0
        for i, mask in enumerate(masks):
            if signs >> i & 1:
                flipped ^= mask
        counts = Counter(-w if flipped >> j & 1 else w for j, w in enumerate(weights))
        hist[tuple(sorted(counts.items()))] += 1
    total = F(0)
    for powers, count in hist.items():
        term = F(count)
        for w, exponent in powers:
            term *= (1 + w) ** exponent
        total += term
    return total / (1 << len(rows))


def as_json(rows, weights):
    return {"rows": rows, "activities": list(map(str, weights))}


def exact_log_bracket(value):
    # Avoid huge powers of the exact numerator and denominator inside atanh.
    # Enclose the argument first, and apply monotonicity of log.
    grid = 1 << 100
    lower = F(math.floor(value * grid), grid)
    high = lower + F(1, grid)
    lo, err = log_enclosure(lower, 20)
    hi, err2 = log_enclosure(high, 20)
    return decimal_outward(lo - err, 16), decimal_outward(hi + err2, 16, upper=True)


def audit(kind, n, trials, *, replay=False):
    rows, weights = (simplex if kind == "simplex" else dense)(n)
    system = System.from_json(as_json(rows, weights))
    assert system.admissible(F(1))
    assert not system.admissible(F(1), strict=True)
    width = len(rows[0])
    assert all(len(row) == width for row in rows)
    # Check saturation on every row independently, including all signs.
    for row in rows:
        ordered = sorted(abs(weights[j]) for j in row)
        x = F(0)
        for w in ordered[1:]:
            x = add_angle(x, w)
        assert x == 1
    if kind == "simplex":
        truth = spin_value(rows, weights)
    else:
        truth = dense_value(n)
    lo, hi = exact_log_bracket(truth)
    model = Deletion(rows, weights)
    assert len(model.columns) == len(weights) and model.factor == 1
    result = log_estimate(model, random.Random(SEED), trials=trials, plan=not replay)
    info = {
        "family": kind,
        "rows": n,
        "width": width,
        "columns": len(weights),
        "system_sha256": system.digest(),
        "log_exact_lower": lo,
        "log_exact_upper": hi,
        "trials": trials,
        "seed": SEED,
        "log_radius_upper": result["log_radius_upper"],
    }
    if replay:
        assert F(result["log_lower"]) <= F(lo) <= F(hi) <= F(result["log_upper"])
        info.update(
            log_lower=result["log_lower"],
            log_upper=result["log_upper"],
            outcomes={str(k): v for k, v in result["outcomes"].items()},
            work=result["work"],
        )
    return info


def main():
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument(
        "--input", choices=["simplex", "dense"], help="emit a JSON instance"
    )
    mode.add_argument("--replay", action="store_true", help="repeat the seeded draws")
    mode.add_argument("--report", action="store_true", help="write the full report")
    parser.add_argument("--size", type=int, help="row count for --input")
    args = parser.parse_args()
    if args.input:
        factory = simplex if args.input == "simplex" else dense
        size = (
            args.size
            if args.size is not None
            else (9 if args.input == "simplex" else 96)
        )
        print(json.dumps(as_json(*factory(size))))
        return
    rows, weights = dense(6)
    direct = sum(enumerate_polynomial(rows, weights, len(weights)))
    assert dense_value(6) == direct == spin_value(rows, weights)
    records = [audit(*case, replay=args.replay or args.report) for case in CASES]
    if args.report:
        print(json.dumps(records, indent=2))
        return
    reference = json.loads(REFERENCE.read_text())
    assert len(records) == len(reference)
    for record, expected in zip(records, reference):
        assert record == {k: expected[k] for k in record}
        print(
            record["family"],
            record["columns"],
            "columns, width",
            record["width"],
            "exact log in",
            record["log_exact_lower"],
            record["log_exact_upper"],
        )
    if args.replay:
        print("All seeded intervals agree and contain the exact log brackets.")


if __name__ == "__main__":
    main()
