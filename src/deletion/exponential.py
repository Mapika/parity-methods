"""Perfect real Gibbs samples and unbiased log draws for parity interactions.

Each row is a spin and each column is a nonempty interaction. For example
{"rows": [[0, 1], [1]], "couplings": ["1/4", "-1/2"]} has energy
sigma_0/4 - sigma_0*sigma_1/2. The normalizer uses the uniform spin average.
No table of spin assignments or of Walsh coefficients is constructed.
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
from count import count
from draw import Choice, Work, coin
from randomized import log_estimate


class Tangent:
    """a[k] = coefficient of x^(2k+1) in tan(x), from y'=1+y^2."""

    def __init__(self):
        self.values = [F(1)]

    def __getitem__(self, k):
        a = self.values
        while len(a) <= k:
            j = len(a)
            a.append(sum(a[i] * a[j - 1 - i] for i in range(j)) / (2 * j + 1))
        return a[k]


class Urn:
    """A stream of t-coins sharing one uniformly mixed inverse temperature."""

    def __init__(self):
        self.red = 1
        self.total = 2

    def toss(self, rng):
        red = rng.randrange(self.total) < self.red
        self.red += int(red)
        self.total += 1
        return red


class Field:
    """An implicit, signed parity rule for one heat-bath conditional mean.

    The cubic words (j,k,k) are exactly compensated in the linear
    coefficient. They can all return zero, even when j=k.
    """

    def __init__(self, row, couplings, coefficients):
        self.coefficients = coefficients
        self.terms = Choice((abs(couplings[j]), j) for j in row)
        self.load = t = self.terms.mass
        self.squares = q = sum((p**2 for p, _ in self.terms.items), F(0))
        self.arity = d = max(1, len(self.terms.items))
        if t > 1:
            raise ValueError("the incident load exceeds the proposal range")
        self.ratio = t**2 / 2
        # The analytic proof gives a[k] <= 2^(-k). Majorize the remaining
        # tail geometrically and keep a separate rejection step in the draw.
        offers = [(t * (1 - q / 3), 0)]
        k = 1
        while k == 1 or t * self.ratio**k * 64 * d > 1 - self.ratio:
            offers.append((coefficients[k] * t ** (2 * k + 1), k))
            k += 1
        self.start = k
        offers.append((t * self.ratio**k / (1 - self.ratio), -1))
        self.gap = 1 - sum(p for p, _ in offers) + t * q / 3
        if self.gap < F(1, 4 * d) or self.gap < t * q / 3:
            raise ValueError("the finite rational proposal test failed at this spin")
        self.orders = Choice(offers, total=1)

    def order(self, rng, urn):
        k = self.orders.draw(rng)
        if k is None:
            return None
        if k == -1:
            k = self.start
            while coin(rng, self.ratio):
                k += 1
            if not coin(rng, (1 << k) * self.coefficients[k]):
                return None
        degree = 2 * k + 1
        if urn is None:
            return degree
        if k == 0:
            # In the degree-three Bernstein basis the thinning probability
            # t(3-Q*t^2)/(3-Q) has coefficients 0,1/(3-Q),2/(3-Q),1.
            red = sum(urn.toss(rng) for _ in range(3))
            return 1 if red == 3 or coin(rng, red / (3 - self.squares)) else None
        return degree if all(urn.toss(rng) for _ in range(degree)) else None

    def rule(self, rng, urn, columns, signs, work):
        degree = self.order(rng, urn)
        if degree is None:
            return None
        work.charges += degree
        labels = [self.terms.draw(rng) for _ in range(degree)]
        if degree == 3 and labels[1] == labels[2]:
            return None
        mask, sign = 0, 1 if degree % 4 == 1 else -1
        for j in labels:
            mask ^= columns[j]
            sign *= signs[j]
        return mask, sign


class Exponential:
    """Substitute one parity at a time, optionally pinning earlier spins."""

    prefix = 0
    constant = F(0)
    factor = F(1)

    def __init__(self, rows, couplings):
        self.columns = [0] * len(couplings)
        self.signs = [1 if w > 0 else -1 for w in couplings]
        self.rows = []
        coefficients = Tangent()
        for i, row in enumerate(rows):
            try:
                self.rows.append(Field(row, couplings, coefficients))
            except ValueError as exc:
                raise ValueError(f"row {i}: {exc}") from exc
            for j in row:
                self.columns[j] |= 1 << i
        if any(not col and w for col, w in zip(self.columns, couplings)):
            raise ValueError("factor out constant interactions before estimating")
        # Hardest spins first. Every subsequent substitution in the draw
        # of spin i has gap at least the certified gap of i.
        self.order = sorted(range(len(rows)), key=lambda i: self.rows[i].gap)
        self.selector = Choice((abs(w), j) for j, w in enumerate(couplings))
        self.scale = self.selector.mass

    @classmethod
    def from_json(cls, data):
        if not isinstance(data, dict) or set(data) != {"rows", "couplings"}:
            raise ValueError("expected exactly rows and couplings")
        system = System.from_json(
            {"rows": data["rows"], "activities": data["couplings"]}
        )
        # Keep empty rows as independent fair spins.
        return cls(data["rows"], [F(x, system.denominator) for x in system.weights])

    def summary(self):
        cost = sum(math.ceil(1 / row.gap) for row in self.rows)
        return {
            "spins": len(self.rows),
            "interactions": len(self.columns),
            "max_load_upper": decimal_outward(
                max((row.load for row in self.rows), default=F(0)), 12, upper=True
            ),
            "max_query_expected_rules_upper": max(
                (math.ceil(1 / row.gap) for row in self.rows), default=0
            ),
            "sample_expected_rules_upper": cost,
        }

    def moment(self, mask, rng, work, pinned=0, negative=0, urn=None):
        """Return a signed unit signal for a parity on the remaining spins."""
        sign = 1
        while mask:
            i = (mask & -mask).bit_length() - 1
            work.decisions += 1
            move = self.rows[i].rule(rng, urn, self.columns, self.signs, work)
            if move is None:
                return 0
            toggle, value = move
            # Each selected support contains i, and the degree is odd.
            # Thus i is removed and the remaining unpinned sites are XORed in.
            mask ^= toggle & ~pinned
            sign *= -value if (negative & toggle).bit_count() % 2 else value
        return sign

    def spin_sample(self, rng, work):
        pinned = negative = 0
        for i in self.order:
            bit = 1 << i
            sign = self.moment(bit, rng, work, pinned, negative)
            if sign < 0 or (not sign and rng.randrange(2)):
                negative |= bit
            pinned |= bit
        return [-1 if (negative >> i) & 1 else 1 for i in range(len(self.rows))]

    def trial(self, rng, work, cutoff=None):
        """Sample log Z by path integration, with one fresh urn per draw."""
        self.bias(cutoff)
        j = self.selector.draw(rng)
        if j is None:
            return 0
        urn = Urn()
        answer = self.signs[j] * self.moment(self.columns[j], rng, work, urn=urn)
        work.steps += urn.total - 2
        return answer

    @staticmethod
    def bias(cutoff):
        if cutoff is not None:
            raise ValueError("this method uses no hard cutoff")
        return F(0)


def run(args, data):
    model = Exponential.from_json(data)
    rng = secrets.SystemRandom() if args.seed is None else random.Random(args.seed)
    if args.command == "spins":
        if args.count < 1:
            raise ValueError("sample count must be positive")
        result = {"status": "plan", "count": args.count}
        if not args.plan:
            work = Work()
            samples = [model.spin_sample(rng, work) for _ in range(args.count)]
            result.update(status="sampled", samples=samples, work=vars(work))
    elif args.command == "log":
        result = log_estimate(
            model,
            rng,
            trials=args.trials,
            epsilon=rational(args.epsilon) if args.epsilon is not None else None,
            failure=rational(args.failure),
            plan=args.plan,
        )
    else:
        if args.single and (args.epsilon is not None or args.failure is not None):
            raise ValueError("a single product has a variance bound only")
        result = count(
            model,
            rng,
            epsilon=rational(args.epsilon if args.epsilon is not None else "1/5"),
            failure=rational(args.failure if args.failure is not None else "1/20"),
            single=args.single,
            plan=args.plan,
        )
    for name in (
        "core_rows",
        "core_columns",
        "cutoff",
        "prefix",
        "free_log_error_upper",
        "cutoff_bias_upper",
    ):
        result.pop(name, None)
    if "work" in result:
        work = result["work"]
        result["work"] = dict(
            rules=work["decisions"], terms=work["charges"], urn_tosses=work["steps"]
        )
    result.update(model.summary())
    if result["status"] in ("sampled", "statistical"):
        if args.seed is None:
            result["randomness"] = "system"
        else:
            result.update(status="diagnostic", randomness="seeded", seed=args.seed)
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    for name, description in (
        ("spins", "perfect samples in input row order"),
        ("log", "estimate log Z with an absolute confidence radius"),
        ("count", "positive unbiased product or relative approximation of Z"),
    ):
        sub = commands.add_parser(name, help=description)
        sub.add_argument("input", help="JSON file or - for stdin")
        sub.add_argument("--seed", type=int, help="reproducible diagnostics only")
        sub.add_argument(
            "--plan",
            action="store_true",
            help="check the rule bounds and estimate work only",
        )
        if name == "spins":
            sub.add_argument("--count", type=int, default=1)
        elif name == "log":
            options = sub.add_mutually_exclusive_group()
            options.add_argument(
                "--trials", type=int, help="draw count (default 10000)"
            )
            options.add_argument(
                "--epsilon", help="plan enough draws for this absolute log error"
            )
            sub.add_argument(
                "--failure", default="0.01", help="failure bound (default 0.01)"
            )
        else:
            sub.add_argument(
                "--single", action="store_true", help="one unbiased product"
            )
            sub.add_argument("--epsilon", help="relative error (default 1/5)")
            sub.add_argument("--failure", help="failure bound (default 1/20)")
    args = parser.parse_args()
    try:
        raw = sys.stdin.read() if args.input == "-" else Path(args.input).read_text()
        print(json.dumps(run(args, json.loads(raw, parse_float=Decimal)), indent=2))
    except (ValueError, ArithmeticError, OSError) as exc:
        print(json.dumps({"status": "inconclusive", "reason": str(exc)}))
        return 2
    return 0


if __name__ == "__main__":
    sys.exit(main())
