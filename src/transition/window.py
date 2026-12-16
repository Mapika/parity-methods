"""Encode a SAT count in the nearest zero of a planar binary code.

The graph depends on the CNF and tree depth, never on a queried threshold.
The optional threshold command finds a dyadic point just above the first
zero of an isolated pair of trees. Only width-three checks are needed.
"""

import argparse
from collections import Counter
from fractions import Fraction as F
from functools import cached_property
import json
from pathlib import Path
import sys

from gadgets import Bit, Matrix


class Cost:
    """Twice a nonnegative quadratic penalty in the XOR basis."""

    def __init__(self, n):
        self.free = n
        self.constant = 0
        self.coefficients = Counter()

    def add(self, inputs, penalty):
        # A literal is (index, complement). Identify repeated arguments.
        ids = tuple(dict.fromkeys(i for i, _ in inputs))
        positions = [(ids.index(i), neg) for i, neg in inputs]
        values = [
            penalty(*(((word >> j) & 1) ^ s for j, s in positions))
            for word in range(1 << len(ids))
        ]
        self.constant += 2 * values[0]
        for mask in range(1, 1 << len(ids)):
            total = sum(
                x * (-1) ** ((i & mask).bit_count()) for i, x in enumerate(values)
            )
            e, rem = divmod(-4 * total, len(values))
            if rem or (e and mask.bit_count() > 2):
                raise ValueError(
                    "the penalty must be quadratic with integer coefficients"
                )
            if e:
                pair = tuple(sorted(j for i, j in enumerate(ids) if mask >> i & 1))
                self.coefficients[pair] += e

    def conjunction(self, a, b):
        z = self.free, 0
        self.free += 1
        self.add([a, b, z], lambda x, y, v: x * y - 2 * x * v - 2 * y * v + 3 * v)
        return z

    def value(self, word):
        return self.constant + sum(
            v
            for indices, v in self.coefficients.items()
            if sum(word >> i & 1 for i in indices) % 2
        )


def cnf_cost(data):
    if not isinstance(data, dict) or set(data) != {"variables", "clauses"}:
        raise ValueError("a CNF requires variables and clauses")
    n, clauses = data["variables"], data["clauses"]
    if type(n) is not int or n < 1 or not isinstance(clauses, list):
        raise ValueError("use at least one variable and a list of clauses")
    cost = Cost(n)
    for clause in clauses:
        if not isinstance(clause, list) or any(
            type(j) is not int or not 1 <= abs(j) <= n for j in clause
        ):
            raise ValueError("invalid CNF literal")
        # A clause fails when every literal is false.
        terms = [(abs(j) - 1, int(j > 0)) for j in clause]
        while len(terms) > 2:
            terms.append(cost.conjunction(terms.pop(), terms.pop()))
        cost.add(terms, lambda *x: int(all(x)))
    return cost


class Rails:
    """Two wires per free bit. When the selector is one they are complements."""

    def __init__(self, cost):
        n = cost.free
        self.free = n
        self.weights = []
        self.rows = []
        self.reverse_bits, self.reverse_rows = set(), set()
        self.selectors = []
        self.pair_rows = []
        self.swaps = 0

        def bit(length=1):
            self.weights.append(length)
            return len(self.weights) - 1

        # The selector runs along the input boundary.
        # Extra copies make the minimum exponent positive even for
        # inconsistent instances with a large constant penalty.
        tracks = []
        for i in range(n):
            sel = bit(1 + cost.constant if i == 0 else 1)
            if i:
                self.rows.append([self.selectors[-1], sel])
            self.selectors.append(sel)
            e = cost.coefficients[(i,)]
            a, b = bit(1 + max(e, 0)), bit(1 + max(-e, 0))
            self.pair_rows.append(len(self.rows))
            self.rows.append([sel, a, b])
            tracks.extend((a, b))

        def exchange(k):
            # Two input copies, one XOR and two output copies.
            a, b, c, d, e = [bit() for _ in range(5)]
            self.rows.extend(([tracks[k], a], [tracks[k + 1], b]))
            self.reverse_bits.update((a, d))
            self.reverse_rows.update((len(self.rows), len(self.rows) + 1))
            self.rows.extend(([a, b, c], [a, c, d], [c, d, e]))
            tracks[k], tracks[k + 1] = d, e
            self.swaps += 1
            return c

        # Reverse the group order. Every unordered pair meets once.
        for i in range(n):
            for j in range(i + 1, n):
                k = 2 * (j - i - 1)
                complement = exchange(k + 1)
                parity = exchange(k)
                exchange(k + 2)
                exchange(k + 1)
                e = cost.coefficients[(i, j)]
                self.weights[parity] += max(e, 0)
                self.weights[complement] += max(-e, 0)

        self.base = (
            2 * n
            + 10 * (n * (n - 1) // 2)
            + sum(max(-x, 0) for x in cost.coefficients.values())
        )


def min_length(free):
    length = 4
    while (1 << (2 * free + 10)) * 5**length >= 8**length:
        length += 4
    return length


def selector(depth, arms=2):
    if depth < 1 or arms < 2 or arms % 4 != 2:
        raise ValueError(
            "positive depth and a root arity congruent to two modulo four are required"
        )
    root = Bit()
    for i in range(1, depth + 1):
        root = Bit(arms=((root, root),) * (arms if i == depth else 2))
    return root


class Window:
    def __init__(self, cost, depth, arms=2, length=None):
        self.rails = Rails(cost)
        self.depth = depth
        self.arms = arms
        if depth < 1 or arms < 2 or arms % 4 != 2:
            raise ValueError("use positive depth and root arity 2 modulo 4")
        self.length = min_length(cost.free) if length is None else length
        if self.length % 4 or self.length < min_length(cost.free):
            raise ValueError("length must be a sufficiently large multiple of four")
        self.exponent = self.length * self.rails.base + 1
        self.core_bits = sum(self.rails.weights) * self.length + 1
        self.core_checks = (
            self.core_bits - len(self.rails.weights) + len(self.rails.rows)
        )
        count = (4**depth - 1) // 3
        self.columns = self.core_bits + 2 * (1 + 2 * arms * count)
        self.checks = self.core_checks + 2 * arms * count + 1

    @cached_property
    def tree(self):
        return selector(self.depth, self.arms)

    @classmethod
    def padded(cls, data, regime):
        """Use quadratic repetition length and at least n times as many
        tree bits as core bits, with n counting inputs, clauses and literals.
        """
        cost = cnf_cost(data)
        n = data["variables"] + sum(1 + len(clause) for clause in data["clauses"])
        length = max(min_length(cost.free), 4 * ((n**2 + 3) // 4))
        core_bits = sum(Rails(cost).weights) * length + 1
        target = n * core_bits
        if regime == "flat":
            # 2*(1+2k) total tree bits, k=4a+2.
            arms = 4 * max(0, (target - 10 + 15) // 16) + 2
            return cls(cost, 1, arms, length)
        if regime != "binary":
            raise ValueError("use binary or flat trees")
        depth = 1
        while 2 * (4 ** (depth + 1) - 1) // 3 < target:
            depth += 1
        return cls(cost, depth, 2, length)

    def expand(self):
        matrix = Matrix()
        ports = []
        for i, w in enumerate(self.rails.weights):
            n = self.length * w + int(i == 0)
            start = matrix.reserve(n)
            matrix.link(start, n)
            ports.append([start, start + (n - 1) // 2, start + n - 1])
        for row in self.rails.rows:
            matrix.rows.append([ports[j].pop(0) for j in row])
        left = self.tree.emit(matrix)
        right = self.tree.emit(matrix)
        matrix.rows.append([left, right, ports[0].pop(0)])
        if len(matrix.rows) != self.checks or matrix.columns != self.columns:
            raise ArithmeticError("invalid matrix dimensions")
        return matrix

    def summary(self):
        return {
            "physical_bits": self.columns,
            "physical_checks": self.checks,
            "free_penalty_bits": self.rails.free,
            "depth": self.depth,
            "root_checks_per_tree": self.arms,
            "repetitions": self.length,
            "base_exponent": self.exponent,
            "adjacent_swaps": self.rails.swaps,
            "row_width_at_most": 3,
            "column_weight_at_most": self.arms + 1,
        }


def power_interval(lo, hi, n, scale):
    """Directed nonnegative interval powering on a fixed grid."""
    low = high = scale
    while n:
        if n & 1:
            low = low * lo // scale
            high = -(-high * hi // scale)
        n >>= 1
        if n:
            lo = lo * lo // scale
            hi = -(-hi * hi // scale)
    return low, high


def root_interval(plan, t, scale):
    """Magnitude on the first branch. None means a pole was reached."""
    lo = hi = t
    for level in range(1, plan.depth + 1):
        if lo >= scale:
            return None
        if hi >= scale:
            raise ArithmeticError("unresolved pole")
        lo = 2 * lo * scale**2 // (scale**2 - lo**2)
        hi = -(-2 * hi * scale**2 // (scale**2 - hi**2))
        h = plan.arms if level == plan.depth else 2
        lo, hi = power_interval(lo, hi, h, scale)
        lo = lo * t // scale
        hi = -(-hi * t // scale)
    return lo, hi


def compare(plan, t, scale, target):
    # Compare (a - 1/a)/(2*t^K) against H+1/2. Stop only when
    # a proof interval is contained within 1/512 of the target.
    pair = root_interval(plan, t, scale)
    if pair is None:
        return 1
    lo, hi = pair
    if hi <= scale:
        return -1
    if lo > 2 * scale:
        return 1
    if t < scale // 4:
        return -1
    low, high = power_interval(t, t, plan.exponent, scale)
    if low <= 0:
        raise ArithmeticError("precision loss")
    left = F(lo**2 - scale**2, 2 * lo * high) if lo > scale else F(0)
    right = F(hi**2 - scale**2, 2 * hi * low)
    if right < target - F(1, 1024):
        return -1
    if left > target + F(1, 1024):
        return 1
    if left >= target - F(1, 512) and right <= target + F(1, 512):
        return 0
    raise ArithmeticError("unresolved comparison")


def calibrate(plan, threshold):
    """A dyadic t giving normalized sign equal to that of #SAT - H - 1/2."""
    if type(threshold) is not int or not 0 <= threshold <= 2**plan.rails.free:
        raise ValueError("the threshold is out of range")
    return center(plan, F(2 * threshold + 1, 2))


def center(plan, target):
    """Bracket an offset, including nonintegral tests for zero location."""
    if not F(1, 4) <= target <= 2**plan.rails.free + 1:
        raise ValueError("the offset is outside the calibration interval")
    precision = 2 * plan.exponent + plan.columns.bit_length() * 4 + 64
    while True:
        scale = 1 << precision
        lo, hi = scale // 4, 5 * scale // 8
        try:
            if (
                compare(plan, lo, scale, target) != -1
                or compare(plan, hi, scale, target) != 1
            ):
                raise ValueError("the selector did not bracket the target")
            while hi - lo > 1:
                mid = (lo + hi) // 2
                side = compare(plan, mid, scale, target)
                if side == 0:
                    return F(mid, scale)
                if side < 0:
                    lo = mid
                else:
                    hi = mid
        except ArithmeticError:
            pass
        precision *= 2


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cnf", help="CNF with signed one-based literals")
    parser.add_argument("--depth", type=int, help="tree depth (default 2)")
    parser.add_argument("--arms", type=int, help="root arity, 2 modulo 4 (default 2)")
    parser.add_argument(
        "--padded",
        choices=("binary", "flat"),
        help="automatic tree sizes in the shrinking-interval reduction",
    )
    parser.add_argument("--length", type=int, help="base path length, 0 modulo 4")
    parser.add_argument("--threshold", type=int, help="evaluate sign at threshold H")
    parser.add_argument(
        "--emit", type=Path, help="write an instance with a dyadic activity"
    )
    parser.add_argument(
        "--point", action="store_true", help="include the full rational t"
    )
    args = parser.parse_args()
    try:
        data = json.loads(Path(args.cnf).read_text())
        if args.padded:
            if any(x is not None for x in (args.depth, args.arms, args.length)):
                parser.error("--padded chooses the depth, root arity and length")
            plan = Window.padded(data, args.padded)
        else:
            plan = Window(
                cnf_cost(data),
                args.depth if args.depth is not None else 2,
                args.arms if args.arms is not None else 2,
                args.length,
            )
        result = plan.summary()
        if args.threshold is not None:
            t = calibrate(plan, args.threshold)
            result.update(
                threshold=args.threshold, dyadic_exponent=t.denominator.bit_length() - 1
            )
            if args.point or args.emit:
                # The number of digits can exceed the default Python limit.
                from decimal import Decimal

                rational = f"{Decimal(t.numerator):f}/{Decimal(t.denominator):f}"
                if args.point:
                    result["t"] = rational
                if args.emit:
                    matrix = plan.expand()
                    with args.emit.open("x") as output:
                        json.dump(
                            {
                                "rows": matrix.rows,
                                "activities": [[0, rational]] * matrix.columns,
                            },
                            output,
                            separators=(",", ":"),
                        )
                        output.write("\n")
        elif args.emit or args.point:
            parser.error("--point and --emit require --threshold")
        print(json.dumps(result, indent=2))
    except (OSError, ValueError, ArithmeticError) as err:
        print(str(err), file=sys.stderr)
        return 2
    return 0


if __name__ == "__main__":
    sys.exit(main())
