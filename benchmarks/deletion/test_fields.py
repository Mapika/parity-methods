"""Exact coefficient and urn checks plus separate seeded end-to-end diagnostics."""

import itertools
import json
import math
import random
import subprocess
import sys
import unittest
from collections import Counter
from decimal import Decimal
from fractions import Fraction as F
from unittest.mock import patch

from fields import Exponential, ROOT, Work, instance, reference
from exponential import Field, Tangent, Urn  # noqa: E402
from randomized import log_estimate  # noqa: E402


class Point:
    def __init__(self, value):
        self.value = value

    def randrange(self, size):
        assert self.value < size
        return self.value


class FieldsTest(unittest.TestCase):
    def test_tangent_and_envelope(self):
        coeff = Tangent()
        self.assertEqual(
            [coeff[i] for i in range(5)],
            [1, F(1, 3), F(2, 15), F(17, 315), F(62, 2835)],
        )
        for k in range(48):
            self.assertTrue(0 < coeff[k] <= F(1, 2**k))
        for d in (1, 2, 4, 9, 23, 100, 509, 1024):
            load = F(785398163397448309615660845819875721, 10**36)
            for values in ([load / d] * d, [load / 2] + [load / (2 * d)] * (d - 1)):
                row = Field(list(range(d)), values, coeff)
                self.assertGreaterEqual(row.gap, F(1, 4 * d))
                offers = dict((k, p) for p, k in row.orders.items)
                self.assertLessEqual(sum(offers.values()), 1)
                self.assertGreaterEqual(row.start, 2)
                for k in range(row.start, row.start + 5):
                    proposed = (
                        offers[-1] * (1 - row.ratio) * row.ratio ** (k - row.start)
                    )
                    actual = proposed * (1 << k) * coeff[k]
                    self.assertEqual(actual, coeff[k] * row.load ** (2 * k + 1))
        self.assertEqual(Field([], [], coeff).gap, 1)
        with self.assertRaises(ValueError):
            Field([0, 1], [F(1, 2)] * 2, coeff)

    def test_order_and_cubic_cancellation(self):
        # Distinct signs, unary terms, shared labels and no hypothesis that
        # the resulting parity masks are linearly independent.
        model = Exponential(
            [[0, 1, 2, 3], [0, 2], [0, 1, 2]], [F(-1, 4), F(1, 5), F(1, 8), F(1, 6)]
        )
        row = model.rows[0]
        offers = {k: p for p, k in row.orders.items}
        load, q = row.load, row.squares
        for t in (F(0), F(1, 7), F(1, 2), F(1)):
            # Mix the four possible numbers of successful t-coins.
            keep = sum(
                math.comb(3, k) * t**k * (1 - t) ** (3 - k) * p
                for k, p in enumerate((F(0), 1 / (3 - q), 2 / (3 - q), F(1)))
            )
            self.assertEqual(offers[0] * keep, t * load * (1 - t * t * q / 3))
            weights = {
                1: offers[0] * keep,
                3: offers[1] * t**3,
            }
            actual, expected = Counter(), Counter()
            for degree in (1, 3):
                for indices in itertools.product(row.terms.items, repeat=degree):
                    probability = math.prod(p / load for p, _ in indices)
                    labels = [j for _, j in indices]
                    mask = 0
                    sign = 1 if degree == 1 else -1
                    for j in labels:
                        mask ^= model.columns[j]
                        sign *= model.signs[j]
                    expected[mask] += sign * probability * (t * load) ** degree / degree
                    with (
                        patch.object(row, "order", return_value=degree),
                        patch.object(row.terms, "draw", side_effect=labels),
                    ):
                        out = row.rule(None, None, model.columns, model.signs, Work())
                    if out is not None:
                        key, sg = out
                        actual[key] += sg * probability * weights[degree]
            self.assertEqual(actual, expected)

    def test_polya_urn(self):
        for length in range(8):
            for pattern in itertools.product([False, True], repeat=length):
                urn = Urn()
                probability = F(1)
                for bit in pattern:
                    red = sum(UrnState(urn).toss(Point(i)) for i in range(urn.total))
                    probability *= F(red if bit else urn.total - red, urn.total)
                    self.assertEqual(urn.toss(Point(0 if bit else urn.total - 1)), bit)
                s = sum(pattern)
                self.assertEqual(probability, F(1, (length + 1) * math.comb(length, s)))

    def test_spin_law_and_integral(self):
        raw = json.loads((ROOT / "examples/interactions.json").read_text())
        model = Exponential.from_json(raw)
        weights = list(map(F, raw["couplings"]))
        truth = {}
        for state in itertools.product((-1, 1), repeat=len(raw["rows"])):
            energy = sum(
                w * math.prod(state[i] for i, row in enumerate(raw["rows"]) if j in row)
                for j, w in enumerate(weights)
            )
            truth[state] = math.exp(energy)
        total = sum(truth.values())
        rng, work = random.Random(1600), Work()
        n = 12000
        counts = Counter(tuple(model.spin_sample(rng, work)) for _ in range(n))
        for state, mass in truth.items():
            self.assertLess(abs(counts[state] / n - mass / total), 0.015)
        self.assertLess(
            work.decisions / n, model.summary()["sample_expected_rules_upper"]
        )
        result = log_estimate(model, rng, trials=n, failure=F(1, 1000000))
        self.assertLess(float(result["log_lower"]), math.log(total / len(truth)))
        self.assertGreater(float(result["log_upper"]), math.log(total / len(truth)))
        for n in (2, 4, 6, 8):
            model = Exponential.from_json(instance(n))
            value = (
                sum(
                    math.exp(
                        float(model.scale / n)
                        * sum(
                            (-1) ** j * math.prod(s[:j] + s[j + 1 :]) for j in range(n)
                        )
                    )
                    for s in itertools.product((-1, 1), repeat=n)
                )
                / 2**n
            )
            self.assertAlmostEqual(math.log(value), float(reference(n)), places=12)

    def test_cli(self):
        cmd = [sys.executable, str(ROOT / "src/deletion/exponential.py")]
        for action in ("log", "spins", "count"):
            args = ["--single"] if action == "count" else []
            out = json.loads(
                subprocess.check_output(
                    [*cmd, action, "-", "--seed", "921", *args],
                    input=json.dumps(instance(4)),
                    text=True,
                )
            )
            self.assertEqual(out["status"], "diagnostic")
            if action == "count":
                self.assertGreater(Decimal(out["estimate"][0]), 0)
        for raw in (
            {"rows": [], "couplings": [1]},
            {"rows": [[0, 0]], "couplings": ["1/8"]},
            {"rows": [[0]], "couplings": [True]},
            {"rows": [[0]], "couplings": ["2"]},
        ):
            run = subprocess.run(
                [*cmd, "spins", "-"],
                input=json.dumps(raw),
                capture_output=True,
                text=True,
            )
            self.assertEqual(run.returncode, 2)
            self.assertEqual(json.loads(run.stdout)["status"], "inconclusive")


class UrnState(Urn):
    """Clone a state to integrate over all possible next choices."""

    def __init__(self, urn):
        self.red, self.total = urn.red, urn.total


if __name__ == "__main__":
    unittest.main()
