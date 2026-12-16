"""Reproduce sign tests, tree contractions and planar routing sizes.

The small examples and all three SAT gaps are expanded into lists of checks.
For SAT, compare with directed intervals from a second evaluation of one
copy of each distinct replacement. For the larger planar SAT construction
we read every emitted check and verify a simultaneous rotation system.
"""

import argparse
from fractions import Fraction as F
import json
from pathlib import Path
import sys

from independent import (
    exact_expansion,
    normalized_interval,
    sphere,
    streamed,
    tree_message,
)

ROOT = Path(__file__).resolve().parents[2]
REFERENCE = Path(__file__).with_name("reference") / "reduction.json"
sys.path.insert(0, str(ROOT / "src/transition"))
from compile import Circuit, Logical, Plan, Planar, gap_circuit  # noqa: E402
from gadgets import Matrix, amplify  # noqa: E402

GRID = 10**14


def certificate(plan, low, high, target):
    error = max(abs(low - target), abs(high - target))
    assert low <= high and error < F(1, 64)
    return {
        **plan.summary(),
        "target": target,
        "lower_units": int(low * GRID // 1),
        "upper_units": int(-(-high * GRID // 1)),
        "absolute_error_units_at_most": int(-(-error * GRID // 1)),
    }


def small(value, t, routed):
    circuit = Circuit(2)
    circuit.require((0, 1), lambda b, x: b == value or x == 1)
    logical = Logical(circuit)
    if routed:
        logical = Planar(logical)
        assert sphere(logical) == 1
    plan = Plan(logical, amplify(t, 3), spacing=5 if routed else 1)
    matrix = plan.expand()
    value_at_t = exact_expansion(matrix, len(logical.rows), t, 3) / logical.scale
    return certificate(plan, value_at_t, value_at_t, 1 - 2 * value)


def cnf_case(cnf, h, cache):
    logical = Logical(gap_circuit(cnf, h))
    plan = Plan(logical, amplify(F(5, 7), 3))
    message = {}
    for (weight, ports), chain in plan.types.items():
        key = weight, ports, logical.precision
        if key not in cache:
            matrix = Matrix()
            chain.emit(matrix)
            assert matrix.columns == chain.size and len(matrix.rows) == chain.checks
            x, y = tree_message(
                matrix.rows, matrix.columns, plan.amp.t, width=3, ports=ports
            )
            assert x > 0 and F(y, x) == chain.effective
            assert 1 - F(1, 2**logical.precision) <= F(y, x) / weight <= 1
            cache[key] = x, y
        message[chain] = cache[key]
    low, high = normalized_interval(plan, message)
    exact = (
        exact_expansion(plan.expand(), len(logical.rows), plan.amp.t, 3) / logical.scale
    )
    assert low <= exact <= high
    return {"threshold": h, **certificate(plan, low, high, 1 - 2 * h)}


def run():
    cnf = json.loads((ROOT / "examples/gap.json").read_text())
    assert cnf == {"variables": 2, "clauses": [[1, -2], [2]]}
    cache = {}
    small_cases = [
        small(value, t, planar)
        for planar, t in ((False, F(5, 7)), (False, F(4, 3)), (True, F(5, 7)))
        for value in (0, 1)
    ]
    gap = [cnf_case(cnf, h, cache) for h in (0, 1, 3)]
    logical = Planar(Logical(gap_circuit(cnf, 1)))
    plan = Plan(logical, amplify(F(5, 7), 3), spacing=10)
    low, high = streamed(plan)
    return {
        "unit_denominator": GRID,
        "fully_expanded": small_cases,
        "sat_full_and_by_type": gap,
        "distinct_measured_trees": len(cache),
        "sat_planar_stream": {
            "threshold": 1,
            "swaps": logical.swaps,
            "logical_checks": len(logical.rows),
            "planar_components": sphere(logical),
            **certificate(plan, low, high, -1),
        },
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--generate", action="store_true", help="write new results to stdout"
    )
    args = parser.parse_args()
    if not __debug__:
        parser.error("this check requires assertions")
    data = run()
    if args.generate:
        print(json.dumps(data, indent=2))
    elif data != json.loads(REFERENCE.read_text()):
        raise AssertionError("the reduction checks differ from the archive")
    else:
        print("9 full expansions and one streamed planar SAT instance reproduced.")
