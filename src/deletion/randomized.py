"""Randomized log estimation and perfect sampling for real parity systems.

Use independent fair bits for the mathematical guarantees. Supplying --seed
is for diagnostics only. For a deterministic certificate use certify.py.
"""

import argparse
import json
import math
import random
import secrets
import sys
from decimal import Decimal
from fractions import Fraction as F
from pathlib import Path

from certify import System, decimal_outward, rational
from draw import Deletion, Work
from perfect import SpinSampler, binary_parts


def unit_log(unit, terms):
    """Enclose log(unit) via the atanh series on 1 <= unit <= 2."""
    x = (unit - 1) / (unit + 1)
    total, power = F(0), x
    for i in range(terms):
        total += 2 * power / (2 * i + 1)
        power *= x * x
    return total, 2 * power / ((2 * terms + 1) * (1 - x * x))


def log_enclosure(value, digits):
    exponent, unit = binary_parts(value)
    # |x| <= 1/3 in both calls. Include the binary exponent in the error.
    terms = 2 * digits + abs(exponent).bit_length()
    fixed, error = unit_log(unit, terms)
    if exponent:
        shift, remainder = unit_log(F(2), terms)
        fixed += exponent * shift
        error += abs(exponent) * remainder
    return fixed, error


def sqrt_upper(value, digits):
    grid = 10**digits
    return F(math.isqrt(math.ceil(value * grid**2) - 1) + 1, grid) if value else F(0)


def concentration(scale, failure):
    """Squared radius times trial count, using ln(2) <= 7/10."""
    if not 0 < failure < 1:
        raise ValueError("failure probability must be in (0,1)")
    bits = (math.ceil(2 / failure) - 1).bit_length()
    return F(7 * bits, 5) * scale**2


def log_estimate(
    model, rng, *, trials=None, epsilon=None, failure=F(1, 100), cutoff=None, plan=False
):
    """An absolute log interval under independent draws, or its cost plan."""
    if trials is not None and (trials <= 0 or epsilon is not None):
        raise ValueError("choose a positive trial count or a tolerance")
    if epsilon is not None and epsilon <= 0:
        raise ValueError("epsilon must be positive")
    digits = 16 if epsilon is None else max(16, 5 + len(str(epsilon.denominator)))
    fixed, enclosure_error = log_enclosure(model.factor, digits)
    bias = model.bias(cutoff)
    squared = concentration(model.scale, failure)
    if epsilon is not None:
        available = epsilon - bias - enclosure_error - F(3, 10**digits)
        if available <= 0:
            raise ValueError("increase the cutoff or omit it to reach this tolerance")
        trials = max(1, math.ceil(squared / available**2))
    if trials is None:
        trials = 10000
    if not model.scale:
        trials = 0

    sampling = sqrt_upper(squared / trials, digits) if trials else F(0)
    error = bias + enclosure_error + sampling

    def upper(x):
        return decimal_outward(x, digits, upper=True)

    result = {
        "status": "plan",
        "core_columns": len(model.columns),
        "core_rows": len(model.rows),
        "prefix": model.prefix,
        "cutoff": cutoff,
        "trials": trials,
        "failure_if_independent": str(failure if trials else 0),
        "range_upper": upper(model.scale),
        "sampling_error_upper": upper(sampling),
        "cutoff_bias_upper": upper(bias),
        "free_log_error_upper": upper(enclosure_error),
        "log_radius_upper": upper(error),
    }
    if plan:
        return result
    work = Work()
    tally = {-1: 0, 0: 0, 1: 0}
    for _ in range(trials):
        tally[model.trial(rng, work, cutoff)] += 1
    center = fixed + model.constant + model.scale * F(tally[1] - tally[-1], trials or 1)
    result.update(
        status="statistical" if trials else "deterministic",
        outcomes=tally,
        log_lower=decimal_outward(center - error, digits),
        log_upper=upper(center + error),
        work=vars(work),
    )
    return result


def run(args, data):
    system = System.from_json(data)
    if not system.admissible(F(1)):
        raise ValueError("the activities fail the column or trimmed angular test")
    weights = [F(w, system.denominator) for w in system.weights]
    rng = secrets.SystemRandom() if args.seed is None else random.Random(args.seed)
    if args.command == "log":
        result = log_estimate(
            Deletion(system.rows, weights, prefix=args.prefix),
            rng,
            trials=args.trials,
            epsilon=rational(args.epsilon) if args.epsilon is not None else None,
            failure=rational(args.failure),
            cutoff=args.cutoff,
            plan=args.plan,
        )
    else:
        if args.count < 1:
            raise ValueError("count must be positive")
        # Retain empty input rows. Each corresponds to an independent fair spin.
        sampler = SpinSampler(data["rows"], weights)
        work = Work()
        if args.command == "spins":
            samples = [sampler.spin_sample(rng, work)[0] for _ in range(args.count)]
        else:
            samples = [sampler.word_sample(rng, work) for _ in range(args.count)]
        result = {
            "status": "sampled",
            "model": args.command,
            "samples": samples,
            "work": vars(work),
        }
    if result["status"] not in ("plan", "deterministic"):
        if args.seed is None:
            result["randomness"] = "system"
        else:
            result.update(status="diagnostic", randomness="seeded", seed=args.seed)
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    for name, description in (
        ("log", "estimate log W with a statistical error bound"),
        ("spins", "sample row spins in input order"),
        ("words", "sample codewords as lists of nonzero column indices"),
    ):
        sub = commands.add_parser(name, help=description)
        sub.add_argument("input", help="JSON file or - for stdin")
        sub.add_argument("--seed", type=int, help="reproducible diagnostics only")
        if name == "log":
            options = sub.add_mutually_exclusive_group()
            options.add_argument(
                "--trials", type=int, help="trial count (default 10000)"
            )
            options.add_argument(
                "--epsilon", help="plan enough draws for this log error"
            )
            sub.add_argument(
                "--failure", default="0.01", help="failure bound (default 0.01)"
            )
            sub.add_argument("--cutoff", type=int, help="optional hard limit on degree")
            sub.add_argument("--prefix", type=int, choices=[0, 2], default=2)
            sub.add_argument(
                "--plan", action="store_true", help="return cost and bounds only"
            )
        else:
            sub.add_argument("--count", type=int, default=1)
    args = parser.parse_args()
    try:
        raw = sys.stdin.read() if args.input == "-" else Path(args.input).read_text()
        result = run(args, json.loads(raw, parse_float=Decimal))
        print(json.dumps(result, indent=2))
    except (ValueError, ArithmeticError, OSError) as exc:
        print(json.dumps({"status": "inconclusive", "reason": str(exc)}))
        return 2
    return 0


if __name__ == "__main__":
    sys.exit(main())
