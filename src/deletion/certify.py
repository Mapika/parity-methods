"""Certify log W for a binary parity-check system with rational real activities.

Input JSON has two fields, rows (lists of distinct, zero-based indices) and
activities (integers, decimal numbers, or strings such as "-3/80").
The error bounds are proved in FourierInference.Envelope, .SharpTail, .Boundary and .Delayed.
"""

import argparse
import ctypes
import hashlib
import json
import math
import subprocess
import sys
from collections import defaultdict
from dataclasses import dataclass
from decimal import Decimal
from fractions import Fraction
from functools import lru_cache
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
ACTIVE = ROOT / "build/deletion/active"
GRID = 10**24  # Every rounding in the packing bound is upward.
# Proved lower endpoints in FourierInference.ThresholdValues.
UNIFORM_LIMIT = Fraction(767148751, 10**9)
BOUNDARY_LIMIT = Fraction(796812130, 10**9)


def rational(value):
    if isinstance(value, bool) or not isinstance(value, (str, int, Decimal, Fraction)):
        raise ValueError(f"expected a rational number, got {value!r}")
    try:
        return Fraction(value)
    except (ValueError, ZeroDivisionError, OverflowError) as error:
        raise ValueError(f"invalid rational number {value!r}") from error


@dataclass
class System:
    rows: list[list[int]]
    weights: list[int]
    denominator: int

    @classmethod
    def from_json(cls, data):
        if not isinstance(data, dict) or set(data) != {"rows", "activities"}:
            raise ValueError(
                "input requires exactly the fields 'rows' and 'activities'"
            )
        if not isinstance(data["rows"], list) or not isinstance(
            data["activities"], list
        ):
            raise ValueError("rows and activities must be arrays")
        activities = list(map(rational, data["activities"]))
        den = math.lcm(*(x.denominator for x in activities))
        weights = [x.numerator * (den // x.denominator) for x in activities]
        rows = []
        for i, row in enumerate(data["rows"]):
            if not isinstance(row, list) or any(
                type(j) is not int or not 0 <= j < len(weights) for j in row
            ):
                raise ValueError(f"invalid column index or row at row {i}")
            if len(set(row)) != len(row):
                raise ValueError(f"duplicate column in row {i}")
            if row:
                rows.append(row)
        return cls(rows, weights, den)

    def digest(self):
        data = json.dumps(
            [self.rows, self.weights, self.denominator], separators=(",", ":")
        )
        return hashlib.sha256(data.encode("ascii")).hexdigest()

    def scaled(self, q):
        """Absolute values on the unit circle for the radial polynomial W(t z/q)."""
        return [
            abs(w) * q.denominator for w in self.weights
        ], self.denominator * q.numerator

    @staticmethod
    def angle_terms(nums, den):
        # Wide checks can have one complicated rational and many small ones.
        # Avoid multiplying its entire denominator into every other term.
        if den.bit_length() <= 64:
            return None
        terms = {}
        for u in nums:
            if u not in terms:
                divisor = math.gcd(u, den)
                terms[u] = (u // divisor, den // divisor)
        return terms

    def admissible(self, q, *, strict=False):
        nums, den = self.scaled(q)
        if max(nums, default=0) >= den:
            return False
        terms = self.angle_terms(nums, den)
        for row in self.rows:
            # Omitting the smallest angle gives the largest residual sum.
            omit = min(row, key=nums.__getitem__)
            a, b = 0, 1
            for j in row:
                if j != omit:
                    u, v = terms[nums[j]] if terms else (nums[j], den)
                    a, b = a * v + b * u, b * v - a * u
                    if a > b or (strict and a == b):
                        return False
        return True

    def choose_q(self, *, allow_boundary=False):
        # Search on a rational grid. Refine near 1 if necessary, after proving slack.
        if not self.admissible(Fraction(1), strict=True):
            if allow_boundary and self.admissible(Fraction(1)):
                return Fraction(1)
            raise ValueError(
                "activities fail the trimmed angular test or the column bound"
                if allow_boundary
                else "the angular test gives no strict slack at the requested activities"
            )
        scale = 10**6
        while not self.admissible(Fraction(scale - 1, scale)):
            scale *= 10
        lo, hi = 0, scale - 1
        while lo + 1 < hi:
            mid = (lo + hi) // 2
            if self.admissible(Fraction(mid, scale)):
                hi = mid
            else:
                lo = mid
        return Fraction(hi, scale)

    def passage_profile(self, q):
        """Return the activity sum, the sum per delay, and the largest term per delay."""
        nums, den = self.scaled(q)
        if not 0 < q <= 1 or not self.admissible(q):
            raise ValueError(
                "q must lie in (0,1] and pass both the column and trimmed angle tests"
            )
        terms = self.angle_terms(nums, den)
        incident = [[] for _ in nums]
        for i, row in enumerate(self.rows):
            # b + i a = product (den + i nums[k]). Remove one factor by
            # multiplying by its conjugate. The common positive scale cancels.
            a, b = 0, 1
            for j in row:
                u, v = terms[nums[j]] if terms else (nums[j], den)
                a, b = a * v + b * u, b * v - a * u
            for j in row:
                u, v = terms[nums[j]] if terms else (nums[j], den)
                top, bottom = a * v - b * u, b * v + a * u
                if not 0 <= top <= bottom or bottom <= 0:
                    raise ArithmeticError("invalid residual angle")
                tangent = (GRID * top + bottom - 1) // bottom
                incident[j].append((tangent, i))
        groups, peaks = defaultdict(int), defaultdict(int)
        for j, choices in enumerate(incident):
            # Weight one on disjoint residual rows, or weight 1/2 when each
            # residual column occurs at most twice. Use the best bound for
            # the modulus and for the starting degree independently.
            choices.sort()
            factor, size = GRID, 0
            used = set()
            for tangent, i in choices:
                row = self.rows[i]
                if used.isdisjoint(row):
                    used.update(row)
                    used.discard(j)
                    size += 1
                    factor = (factor * tangent + GRID - 1) // GRID
                    if not factor:
                        break
            if factor and size < len(choices):
                count = 0
                squared = GRID**2
                once, twice = set(), set()
                for tangent, i in choices:
                    row = self.rows[i]
                    if twice.isdisjoint(row):
                        twice.update(once.intersection(row))
                        once.update(row)
                        once.discard(j)
                        count += 1
                        squared = (squared * tangent + GRID - 1) // GRID
                # sqrt of a grid-squared integer, rounded towards +infinity.
                half = math.isqrt(squared - 1) + 1 if squared else 0
                factor = min(factor, half)
                size = max(size, (count + 1) // 2)
            if factor and nums[j]:
                # Cap the credit to keep the size of q^d independent of column
                # degree. A smaller certified delay always gives a valid bound.
                d = min(size, 64)
                charge = factor * nums[j]
                groups[d] += charge
                peaks[d] = max(peaks[d], charge)

        def normalize(values):
            return {d: Fraction(w, GRID * den) for d, w in sorted(values.items())}

        return Fraction(sum(nums), den), normalize(groups), normalize(peaks)

    def packing_profile(self, q):
        """Group column bounds by the number of provably vanishing degrees."""
        activity, groups, _ = self.passage_profile(q)
        return activity, groups

    def budgets(self, q):
        """Activity-only and packing bounds, ignoring the starting degrees."""
        activity, groups = self.packing_profile(q)
        return activity, sum(groups.values(), Fraction(0))


def tail(budget, q, order):
    return budget * q ** (order + 1) / ((order + 1) * (1 - q))


def delayed_tail(groups, q, order):
    """Sum only the possible terms of each column's log remainder."""
    return sum(
        (tail(c, q, max(order, d)) for d, c in groups.items()), start=Fraction(0)
    )


def passage_tail(groups, peaks, q, order):
    """First passage at degree order+1, valid up to and including q=1.

    Use the worst denominator per delay. This avoids summing potentially
    millions of rationals with unrelated denominators.
    """
    result = Fraction(0)
    for d, budget in groups.items():
        degree = max(d, order) + 1
        result += budget * q**degree / (degree * (1 - peaks[d] * q ** (d + 1)))
    return result


@lru_cache(maxsize=2048)
def log_factor(ticks):
    """Upper bound for -log(1-x)/x on 0 <= x <= ticks/GRID <= 1/2.

    Expand 2 atanh(x/(2-x))/x as a positive series. Stop early when the
    remaining geometric majorant is below grid precision. Rounding the
    common factor once avoids enormous unrelated rational denominators.
    """
    if not 0 <= ticks <= GRID // 2:
        raise ValueError("the block majorant requires a cap at most 1/2")
    x = Fraction(ticks, GRID)
    ratio = (x / (2 - x)) ** 2
    total, power = Fraction(0), Fraction(1)
    n = 0
    while power * GRID > 1:
        total += power / (2 * n + 1)
        n += 1
        power *= ratio
    total += power / (1 - ratio)
    return Fraction(math.ceil(GRID * 2 * total / (2 - x)), GRID)


def scalar_tail_upper(x, skip):
    """Bound sum(x**k / k, k > skip), including very nearly unit x."""
    if not 0 <= x < 1 or skip < 0:
        raise ValueError("the log tail needs a radius in [0,1) and a nonnegative order")
    if x <= Fraction(1, 2):
        ticks = math.ceil(x * GRID)
        if not skip:
            return x * log_factor(ticks)
        # Keep the leading power exact even when it is below grid precision.
        cap = Fraction(ticks, GRID)
        total, power, k = Fraction(0), Fraction(1), skip + 1
        while power * GRID > 1:
            total += power / k
            power *= cap
            k += 1
        total += power / (k * (1 - cap))
        return x ** (skip + 1) * Fraction(math.ceil(GRID * total), GRID)

    # Factor 1-x = 2^(-m) (1-y), with 0 <= y < 1/2. Neither log
    # evaluation has a slow series and no radius gets rounded to one.
    gap = 1 - x
    m = gap.denominator.bit_length() - gap.numerator.bit_length()
    if gap * (1 << m) > 1:
        m -= 1
    y = 1 - gap * (1 << m)
    total = m * log_factor(GRID // 2) / 2 + y * log_factor(math.ceil(y * GRID))
    power = x
    for k in range(1, skip + 1):
        total -= power / k
        power *= x
    return total


def code_envelope(peak, q, order, delay):
    """Maximize over repetition lengths using the first of each equal quotient.

    For fixed floor(order / length), larger lengths can only decrease the
    numerator and increase the denominator. There are O(sqrt(order)+1) blocks.
    """
    limit = BOUNDARY_LIMIT if q == 1 else UNIFORM_LIMIT
    if peak <= limit:
        length = max(order, delay) + 1
        return scalar_tail_upper(peak * q**length, 0) / length
    best = Fraction(0)
    length = delay + 1
    while True:
        skip = order // length
        candidate = scalar_tail_upper(peak * q**length, skip) / length
        best = max(best, candidate)
        if not skip:
            return best
        length = order // skip + 1


def sharp_tail(groups, peaks, q, order):
    """Binary-code envelope and independent first-passage comparison."""
    result = Fraction(0)
    for d, budget in groups.items():
        degree = max(d, order) + 1
        discount = q**degree
        peak = peaks[d]
        passage = discount / (degree * (1 - peak * q ** (d + 1)))
        if peak <= Fraction(1, 2):
            # For small caps the last length attains the maximum.
            sharp = discount * log_factor(math.ceil(GRID * peak * discount)) / degree
        else:
            # Each monomial after dividing by peak has nonnegative powers
            # of peak. Their maximum is therefore also increasing.
            sharp = code_envelope(peak, q, order, d) / peak
        result += budget * min(passage, sharp)
    return result


def decimal_outward(x, digits, *, upper=False):
    """Fixed-point directed rounding, including negative endpoints."""
    scale = 10**digits
    integer = x.numerator * scale
    y = -(-integer // x.denominator) if upper else integer // x.denominator
    whole, part = divmod(abs(y), scale)
    return f"{'-' if y < 0 else ''}{whole}.{part:0{digits}d}"


def enumerate_polynomial(rows, weights, order):
    """Direct word enumeration for small standalone runs, independent of deletion."""
    if len(weights) > 20:
        raise ValueError("direct enumeration supports up to 20 variables")
    masks = [sum(1 << j for j in row) for row in rows]
    poly = [0] * (order + 1)
    for word in range(1 << len(weights)):
        k = word.bit_count()
        if k <= order and all((mask & word).bit_count() % 2 == 0 for mask in masks):
            poly[k] += math.prod(w for j, w in enumerate(weights) if word >> j & 1)
    return poly


def enumerate_derivative(rows, weights, order):
    poly = enumerate_polynomial(rows, weights, order)
    result = [0]
    for k in range(1, order + 1):
        result.append(k * poly[k] - sum(poly[i] * result[k - i] for i in range(1, k)))
    return result[1:]


def active_derivative(rows, weights, order, timeout):
    if not ACTIVE.is_file():
        raise ValueError("build the GMP engine with 'make build/deletion/active'")
    if max(map(len, rows)) > 15:
        raise ValueError("the active engine supports rows of width at most 15")
    if max(map(abs, weights)) >= 1 << (ctypes.sizeof(ctypes.c_long) * 8 - 1):
        raise ValueError(
            "scaled numerators exceed the signed long range of the active engine"
        )
    records = [[len(rows), len(weights), order], weights]
    records.extend([len(row), *row] for row in rows)
    data = "".join(" ".join(map(str, record)) + "\n" for record in records)
    proc = subprocess.run(
        [ACTIVE],
        input=data,
        text=True,
        capture_output=True,
        timeout=timeout,
        check=True,
    )
    result = list(map(int, proc.stdout.split()))
    if len(result) != order:
        raise ArithmeticError(
            "the active engine returned an incomplete coefficient list"
        )
    return result


def coefficients(system, order, engine="auto", timeout=None):
    if not order:
        return [], "constant"
    indices = sorted({j for row in system.rows for j in row})
    mapping = {j: i for i, j in enumerate(indices)}
    weights = [system.weights[j] for j in indices]
    rows = [[mapping[j] for j in row] for row in system.rows]
    if engine == "auto":
        engine = "enumerate" if len(indices) <= 16 else "active"
    if not indices:
        result, engine = [0] * order, "free"
    elif engine == "enumerate":
        result = enumerate_derivative(rows, weights, order)
    elif engine == "active":
        result = active_derivative(rows, weights, order, timeout)
    else:
        raise ValueError(f"unknown engine {engine!r}")
    # A missing column contributes log(1 + t w). Restore all such terms exactly.
    for j, w in enumerate(system.weights):
        if j not in mapping:
            power = w
            for k in range(order):
                result[k] += power
                power *= -w
    return result, engine


def certificate(
    system,
    epsilon,
    *,
    q=None,
    max_order=12,
    plan=False,
    engine="auto",
    timeout=None,
    bound="sharp",
):
    epsilon = rational(epsilon)
    if epsilon <= 0 or max_order < 0:
        raise ValueError("epsilon must be positive and max-order nonnegative")
    if timeout is not None and (not math.isfinite(timeout) or timeout <= 0):
        raise ValueError("timeout must be positive and finite")
    if bound not in ("sharp", "passage", "delayed"):
        raise ValueError("bound must be sharp, passage or delayed")
    if q is None:
        # A smaller disk parameter saves powers of q. A larger one may give
        # much smaller products of tangents. Compare a few admissible choices.
        first = system.choose_q(allow_boundary=bound != "delayed")
        candidates = sorted({first, max(first, Fraction(1, 2)), (first + 1) / 2})
    else:
        candidates = [rational(q)]

    def evaluate(scale):
        if scale == 1 and bound == "delayed":
            raise ValueError("the delayed bound needs q < 1")
        activity, groups, peaks = system.passage_profile(scale)
        for order in range(max_order + 1):
            if bound == "delayed":
                error = delayed_tail(groups, scale, order)
            elif bound == "passage":
                error = passage_tail(groups, peaks, scale, order)
            else:
                error = sharp_tail(groups, peaks, scale, order)
            if error <= epsilon:
                return scale, activity, groups, peaks, order, error
        return scale, activity, groups, peaks, None, error

    def quality(choice):
        _, _, _, _, order, error = choice
        return (order is None, order or 0, error)

    q, unpacked, groups, peaks, k, error = min(map(evaluate, candidates), key=quality)
    packed = sum(groups.values(), Fraction(0))
    m = len(system.weights)
    info = {
        "status": "plan",
        "system_sha256": system.digest(),
        "variables": m,
        "nonempty_checks": len(system.rows),
        "denominator": system.denominator,
        "epsilon": str(epsilon),
        "q": str(q),
        "bound": bound,
        "peak_by_delay": {str(d): str(c) for d, c in peaks.items()},
        "activity_budget": str(unpacked),
        "packing_budget_upper": str(packed),
        "packing_by_delay": {str(d): str(c) for d, c in groups.items()},
        "order": k,
        "max_order": max_order,
    }
    if k is None:
        info.update(
            status="inconclusive",
            reason="the guaranteed order exceeds max-order",
            bound_at_max_order=str(error),
        )
        return info
    info["log_error_bound"] = str(error)
    info["passage_bound_at_order"] = str(passage_tail(groups, peaks, q, k))
    if q < 1:
        info.update(
            delayed_bound_at_order=str(delayed_tail(groups, q, k)),
            packing_bound_at_order=str(tail(packed, q, k)),
            degree_bound_at_order=str(tail(m, q, k)),
        )
    if plan:
        return info
    try:
        values, used = coefficients(system, k, engine, timeout)
    except subprocess.TimeoutExpired:
        info.update(
            status="inconclusive", reason="the active engine exceeded the timeout"
        )
        return info
    estimate = sum(
        (
            Fraction(value, i * system.denominator**i)
            for i, value in enumerate(values, 1)
        ),
        start=Fraction(0),
    )
    # Resolve very small errors even when the requested tolerance was loose.
    precision = error or epsilon
    digits = max(
        16, 3 + len(str(precision.denominator)) - len(str(precision.numerator))
    )
    info.update(
        status="certified",
        engine=used,
        derivative_coefficients=values,
        log_estimate=str(estimate),
        log_lower=decimal_outward(estimate - error, digits),
        log_upper=decimal_outward(estimate + error, digits, upper=True),
    )
    return info


def lean_source(system, result):
    """Emit a theorem over the actual rational matrix and interval, with no external oracle."""
    size = len(system.weights)
    poly = enumerate_polynomial(system.rows, system.weights, size)
    v = sum(Fraction(c, system.denominator**i) for i, c in enumerate(poly))
    if v <= 0:
        raise ArithmeticError("the independently enumerated value must be positive")
    center = Fraction(result["log_estimate"])
    err = Fraction(result["log_error_bound"])
    # Match the exact atanh majorant used in Exact.lean. These computations
    # only find a witness. Lean rechecks every premise by kernel reduction.
    x = (v - 1) / (v + 1)
    estimate, power = Fraction(0), x
    for n in range(129):
        radius = 2 * abs(power) / (1 - x * x)
        if center - err <= estimate - radius and estimate + radius <= center + err:
            break
        estimate += 2 * power / (2 * n + 1)
        power *= x * x
    else:
        raise ValueError("the independent Lean enclosure needs more than 128 terms")
    columns = [[] for _ in system.weights]
    for i, row in enumerate(system.rows):
        for j in row:
            columns[j].append(i)
    supports = ", ".join(
        "{" + ", ".join(map(str, column)) + "}" if column else "∅" for column in columns
    )
    activities = ", ".join(str(Fraction(w, system.denominator)) for w in system.weights)
    # Interpolate only integers and normalised rational literals, never raw input.
    return f"""import FourierInference.Exact

-- Generated from system {system.digest()}.
-- Each column is the set of checks that contain it.
open FourierInference Finset
namespace CheckedInput

def columns : Fin {size} → Finset (Fin {len(system.rows)}) := ![{supports}]
def activities : Fin {size} → ℚ := ![{activities}]
def value : ℚ := {v}
def center : ℚ := {center}
def errorBound : ℚ := {err}
def tolerance : ℚ := {Fraction(result["epsilon"])}
def lower : ℚ := {Fraction(result["log_lower"])}
def upper : ℚ := {Fraction(result["log_upper"])}

set_option maxHeartbeats 4000000 in
theorem interval :
    let W := weightEnumerator columns (fun j => (activities j : ℂ)) univ
    W = (value : ℂ) ∧ 0 < W.re ∧
      |Real.log W.re - (center : ℝ)| ≤ (errorBound : ℝ) ∧
      (errorBound : ℝ) ≤ (tolerance : ℝ) ∧
      (lower : ℝ) ≤ Real.log W.re ∧ Real.log W.re ≤ (upper : ℝ) := by
  apply check_certificate columns activities value center errorBound tolerance lower upper {n}
  all_goals decide +kernel

#print axioms interval
end CheckedInput"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", help="JSON file or - for stdin")
    parser.add_argument(
        "--epsilon", default="1e-6", help="absolute log tolerance (default 1e-6)"
    )
    parser.add_argument("--q", help="optional rational radial parameter in (0,1]")
    parser.add_argument(
        "--bound",
        choices=["sharp", "passage", "delayed"],
        default="sharp",
        help="code envelope (default), first passage, or earlier bound for q < 1",
    )
    parser.add_argument(
        "--max-order", type=int, default=12, help="Taylor order cap (default 12)"
    )
    parser.add_argument(
        "--timeout", type=float, help="maximum seconds for the GMP subprocess"
    )
    parser.add_argument(
        "--engine", choices=["auto", "enumerate", "active"], default="auto"
    )
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument(
        "--plan", action="store_true", help="compute order and bounds only"
    )
    mode.add_argument(
        "--lean",
        action="store_true",
        help="emit Lean proof source for a small input instead of JSON",
    )
    args = parser.parse_args()
    try:
        raw = sys.stdin.read() if args.input == "-" else Path(args.input).read_text()
        system = System.from_json(json.loads(raw, parse_float=Decimal))
        result = certificate(
            system,
            rational(args.epsilon),
            q=rational(args.q) if args.q is not None else None,
            max_order=args.max_order,
            plan=args.plan,
            engine=args.engine,
            timeout=args.timeout,
            bound=args.bound,
        )
        if args.lean:
            if result["status"] != "certified":
                raise ValueError(result["reason"])
            output = lean_source(system, result)
        else:
            output = json.dumps(result, indent=2)
    except (ValueError, ArithmeticError, subprocess.CalledProcessError, OSError) as exc:
        print(
            json.dumps({"status": "inconclusive", "reason": str(exc)}),
            file=sys.stderr if args.lean else sys.stdout,
        )
        return 2
    print(output)
    return 0 if result["status"] in {"plan", "certified"} else 2


if __name__ == "__main__":
    sys.exit(main())
