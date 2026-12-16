"""Dense real exponential systems with a closed-form independent reference."""

import argparse
import json
import random
import sys
from decimal import Decimal, localcontext
from fractions import Fraction as F
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "src/deletion"))
from exponential import Exponential  # noqa: E402
from randomized import log_estimate  # noqa: E402
from draw import Work  # noqa: E402
from certify import decimal_outward  # noqa: E402


ARCHIVE = Path(__file__).with_name("reference") / "fields.json"
SEED = 16122026
LOAD = F(785398, 1000000)
SIZES = (16, 64, 256)


def instance(n):
    """The matrix is I+11' over F_2, an involution for even n."""
    if n < 2 or n % 2:
        raise ValueError("use an even number of spins, at least two")
    return {
        "rows": [[j for j in range(n) if j != i] for i in range(n)],
        "couplings": [str((-1) ** j * LOAD / (n - 1)) for j in range(n)],
    }


def reference(n):
    # The transformed spins are independent. High precision values here
    # are for comparison only. The CLI has its own rational error bound.
    with localcontext() as ctx:
        ctx.prec = 60
        j = Decimal(LOAD.numerator) / (LOAD.denominator * (n - 1))
        value = n * ((j.exp() + (-j).exp()) / 2).ln()
        return str(value.quantize(Decimal("1e-16")))


def audit(n, replay):
    model = Exponential.from_json(instance(n))
    all_sites = (1 << n) - 1
    # Verify both directions of the binary change of coordinates.
    full = 0
    for j, mask in enumerate(model.columns):
        assert mask == all_sites ^ (1 << j)
        full ^= mask
    assert full == all_sites
    assert all(full ^ mask == 1 << j for j, mask in enumerate(model.columns))
    row = model.rows[0]
    assert all(
        r.arity == n - 1 and r.load == LOAD and r.gap == row.gap for r in model.rows
    )
    result = {
        "spins": n,
        "arity": n - 1,
        "load": str(LOAD),
        "log_reference": reference(n),
        "gap_lower": decimal_outward(row.gap, 12),
        "expected_rules_upper": model.summary()["sample_expected_rules_upper"],
    }
    assert result["expected_rules_upper"] <= 4 * (n - 1) * n
    if replay:
        rng = random.Random(SEED)
        work = Work()
        samples = [model.spin_sample(rng, work) for _ in range(8)]
        assert all(len(s) == n and set(s) <= {-1, 1} for s in samples)
        result.update(
            seed=SEED, samples=len(samples), rules=work.decisions, terms=work.charges
        )
        stat = log_estimate(model, rng, trials=2048, failure=F(1, 100))
        assert (
            F(stat["log_lower"]) <= F(result["log_reference"]) <= F(stat["log_upper"])
        )
        result.update(
            log_trials=stat["trials"],
            log_lower=stat["log_lower"],
            log_upper=stat["log_upper"],
            log_rules=stat["work"]["decisions"],
        )
    return result


def main():
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument(
        "--input", type=int, help="emit an instance of the given even size"
    )
    mode.add_argument(
        "--report", action="store_true", help="print regenerated measurements"
    )
    mode.add_argument("--replay", action="store_true", help="compare seeded runs too")
    args = parser.parse_args()
    if args.input is not None:
        print(json.dumps(instance(args.input)))
        return
    results = [audit(n, args.report or args.replay) for n in SIZES]
    if args.report:
        print(json.dumps(results, indent=2))
        return
    expected = json.loads(ARCHIVE.read_text())
    assert len(expected) == len(results)
    for result, stored in zip(results, expected):
        for k, v in result.items():
            assert v == stored[k], (k, v, stored[k])
        print(
            result["spins"],
            "spins, certified refresh probability >=",
            result["gap_lower"],
        )
    if args.replay:
        assert results == expected
        print("All exponential-model diagnostics reproduced.")


if __name__ == "__main__":
    main()
