"""Independent exact checks for the log certificate tool."""

import itertools
import json
import random
import subprocess
import sys
import unittest
from fractions import Fraction as F
from pathlib import Path
from unittest.mock import patch

from cases import exhaustive

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "src/deletion"))
import certify  # noqa: E402


def log_enclosure(w):
    # log w = 2 atanh x. Bound the remainder for either sign of x.
    x = (w - 1) / (w + 1)
    estimate = 2 * sum(x ** (2 * j + 1) / (2 * j + 1) for j in range(25))
    error = 2 * abs(x) ** 51 / (51 * (1 - x * x))
    return estimate - error, estimate + error


def system(rows, activities):
    return certify.System.from_json({"rows": rows, "activities": activities})


class CertificateTests(unittest.TestCase):
    def assert_enclosed(self, data, result, tolerance):
        self.assertEqual(result["status"], "certified")
        order = result["order"]
        # Nullspace elimination enumerates the words independently of both engines.
        derivative, poly = exhaustive(
            data.rows, data.weights, max(len(data.weights), order)
        )
        self.assertEqual(derivative[:order], result["derivative_coefficients"])
        value = sum(F(c, data.denominator**i) for i, c in enumerate(poly))
        self.assertGreater(value, 0)
        low, high = log_enclosure(value)
        t = F(result["log_estimate"])
        err = F(result["log_error_bound"])
        self.assertLessEqual(F(result["log_lower"]), t - err)
        self.assertLessEqual(t - err, low)
        self.assertLessEqual(high, t + err)
        self.assertLessEqual(t + err, F(result["log_upper"]))
        self.assertLessEqual(err, tolerance)
        self.assertLessEqual(
            F(result["packing_budget_upper"]), F(result["activity_budget"])
        )
        profile = {int(d): F(v) for d, v in result["packing_by_delay"].items()}
        q = F(result["q"])
        self.assertEqual(sum(profile.values()), F(result["packing_budget_upper"]))
        peaks = {int(d): F(v) for d, v in result["peak_by_delay"].items()}
        self.assertEqual(profile.keys(), peaks.keys())
        for d in peaks:
            self.assertTrue(0 < peaks[d] <= profile[d] and peaks[d] < 1)

        def bound(k):
            if result["bound"] == "delayed":
                return certify.delayed_tail(profile, q, k)
            if result["bound"] == "sharp":
                return certify.sharp_tail(profile, peaks, q, k)
            return sum(
                c
                * q ** (max(k, d) + 1)
                / ((max(k, d) + 1) * (1 - peaks[d] * q ** (d + 1)))
                for d, c in profile.items()
            )

        self.assertEqual(err, bound(order))
        passage = certify.passage_tail(profile, peaks, q, order)
        self.assertEqual(passage, F(result["passage_bound_at_order"]))
        if result["bound"] != "delayed":
            self.assertLessEqual(err, passage)
        if q < 1:
            self.assertLessEqual(err, F(result["degree_bound_at_order"]))
            self.assertLessEqual(err, F(result["packing_bound_at_order"]))
            self.assertLessEqual(err, F(result["delayed_bound_at_order"]))
        if order:
            self.assertGreater(bound(order - 1), tolerance)

    def test_log_factor(self):
        for ticks in [0, 1, 10**10, certify.GRID // 3, certify.GRID // 2]:
            x = F(ticks, certify.GRID)
            bound = certify.log_factor(ticks)
            # Independent power series for -log(1-x)/x with a geometric tail.
            exact = sum(x**n / (n + 1) for n in range(120))
            self.assertLessEqual(exact, bound)
            self.assertLessEqual(bound, exact + F(5, certify.GRID))
            if ticks:
                self.assertLessEqual(exact + x**120 / (121 * (1 - x)), bound)
        with self.assertRaises(ValueError):
            certify.log_factor(certify.GRID // 2 + 1)

    def test_signed_random(self):
        rng = random.Random(1601226)
        for i in range(100):
            m = rng.randint(1, 10)
            weights = [rng.randint(-7, 7) for _ in range(m)]
            rows = [
                rng.sample(range(m), rng.randint(1, min(m, 5)))
                for _ in range(rng.randint(0, 9))
            ]
            data = certify.System(rows, weights, 200)
            eps = F(1, 10 ** rng.randint(3, 9))
            order = 16
            active = certify.certificate(data, eps, max_order=order, engine="active")
            enum = certify.certificate(data, eps, max_order=order, engine="enumerate")
            with self.subTest(case=i):
                self.assert_enclosed(data, active, eps)
                for key in active.keys() - {"engine"}:
                    self.assertEqual(active[key], enum[key])

    def test_boundary_and_slack(self):
        # On deleting the smallest scaled activity, atan(1/2)+atan(1/3)=pi/4.
        data = system([[0, 1, 2]], ["1/4", "1/6", "-1/8"])
        self.assertEqual(data.choose_q(), F(1, 2))
        self.assertTrue(data.admissible(F(1, 2)))
        self.assertFalse(data.admissible(F(499999, 10**6)))
        self.assert_enclosed(
            data, certify.certificate(data, "1e-4", q="1/2"), F(1, 10000)
        )
        edge = system([[0, 1, 2]], ["1/2", "1/3", "-1/4"])
        with self.assertRaises(ValueError):
            certify.certificate(edge, "1/8", bound="delayed")
        edge_result = certify.certificate(edge, "1/8")
        self.assert_enclosed(edge, edge_result, F(1, 8))
        self.assertEqual(edge_result["q"], "1")
        self.assertEqual(edge_result["order"], 8)
        self.assertEqual(certify.certificate(edge, "1/8", bound="passage")["order"], 10)
        self.assertNotIn("delayed_bound_at_order", edge_result)
        with self.assertRaises(ValueError):
            certify.certificate(system([[0, 1, 2]], ["1/2", "0.334", "1/4"]), 1)
        near = system([[0, 1]], ["0.999999999", "0"])
        self.assertGreater(near.choose_q(), F(999999999, 10**9))
        # A large sum may wrap through multiple tangent poles. Test every partial sum.
        self.assertFalse(system([list(range(15))], ["0.9"] * 15).admissible(F(1)))

    def test_special_cases(self):
        for data in [
            system([], []),
            system([[], []], ["-0.1", "1/8"]),
            system([[0], [1]], ["1/10", "0"]),
            system([[1, 2], [1, 2], []], ["-1/50", ".07", "-.08", "1/50"]),
            system([[0, 1, 2]], [0, "0.01", "-0.0125"]),
        ]:
            self.assert_enclosed(data, certify.certificate(data, "1e-7"), F(1, 10**7))

    def test_packing(self):
        # Two disjoint residual rows at column zero allow a product. The other
        # columns each contribute (1/5)^2. No rounding is necessary here.
        data = system([[0, 1], [0, 2]], ["1/10"] * 3)
        self.assertEqual(data.budgets(F(1, 2)), (F(3, 5), F(11, 125)))
        # A duplicate residual constraint must never be charged twice.
        data = system([[0, 1], [0, 1]], ["1/10"] * 2)
        self.assertEqual(data.budgets(F(1, 2)), (F(2, 5), F(2, 25)))
        # Non-terminating decimal tangent products are rounded up.
        data = system([[0, j] for j in range(1, 6)], ["1/6"] * 6)
        upper = data.budgets(F(1, 2))[1]
        exact = F(1, 3) ** 6 + 5 * F(1, 3) ** 2
        self.assertLessEqual(exact, upper)
        self.assertLess(upper, exact + F(10, certify.GRID))

    def test_fractional_delay(self):
        # After removing column 0, the residual checks on 1, 2, 3 form a
        # triangle. Only one can be taken integrally. All three fit at 1/2.
        data = system([[0, 1, 2], [0, 2, 3], [0, 1, 3]], ["1/16"] * 4)
        q = F(1, 2)
        _, groups = data.packing_profile(q)
        self.assertEqual(set(groups), {1, 2})
        u = F(16, 63)  # tan(2 arctan(1/8))
        self.assertLess(groups[2], u / 8)
        self.assertLessEqual(u**3 / 64, groups[2] ** 2)
        self.assertLess((groups[2] - F(1, certify.GRID)) ** 2, u**3 / 64)
        self.assertLessEqual(3 * u / 8, groups[1])
        result = certify.certificate(data, "0.026", q=q)
        self.assertEqual(result["order"], 0)
        self.assertGreater(F(result["packing_bound_at_order"]), F(13, 500))
        self.assert_enclosed(data, result, F(13, 500))
        # A third occurrence cannot receive another half unit.
        copies = system([[0, 1]] * 3, ["1/10"] * 2)
        self.assertEqual(copies.packing_profile(q)[1], {1: F(2, 25)})

    def test_limits_and_invalid_inputs(self):
        data = system([[0, 1]], ["0.25", "-.25"])
        small = certify.certificate(data, "1e-12", max_order=1)
        self.assertEqual(small["status"], "inconclusive")
        self.assertNotIn("log_estimate", small)
        self.assert_enclosed(data, certify.certificate(data, "1/64", q="1"), F(1, 64))
        with self.assertRaises(ValueError):
            certify.certificate(data, 1, q="1", bound="delayed")
        for q in ["0", "1/4", "3/2"]:
            with self.assertRaises(ValueError):
                certify.certificate(data, "1e-6", q=q)
        with patch.object(
            certify.subprocess,
            "run",
            side_effect=subprocess.TimeoutExpired("active", 1),
        ):
            self.assertEqual(
                certify.certificate(data, "1e-4", engine="active")["status"],
                "inconclusive",
            )
        for rows, weights in [
            ([[0, 0]], [0]),
            ([[1]], [0]),
            ([[-1]], [0]),
            ([[False]], [0]),
            ([], ["0/0"]),
            ([], [True]),
            ([], ["NaN"]),
            ([], [0.2]),
        ]:
            with self.assertRaises(ValueError):
                system(rows, weights)
        with self.assertRaises(ValueError):
            certify.active_derivative([list(range(16))], [1] * 16, 5, None)
        with self.assertRaises(ValueError):
            certify.active_derivative([[0]], [2**90], 5, None)

    def test_repetition(self):
        # A pair equation for every pair of columns. With these weights the
        # complete enumerator is 1 + 4^-64 and no series terms are needed.
        data = system(
            [list(pair) for pair in itertools.combinations(range(64), 2)], ["1/4"] * 64
        )
        eps = F(1, 10**12)
        result = certify.certificate(data, eps)
        self.assertEqual(result["status"], "certified")
        self.assertEqual(result["order"], 0)
        self.assertEqual(result["log_estimate"], "0")
        self.assertLess(F(1, 4**64), F(result["log_error_bound"]))
        self.assertLess(F(result["log_error_bound"]), eps)
        self.assertEqual(F(result["q"]), F(250001, 10**6))
        self.assertEqual(set(result["packing_by_delay"]), {"63"})
        self.assertLess(F(result["log_error_bound"]), F(3, 10**39))
        exact = F(1, 4**64 - 1)
        self.assertGreaterEqual(F(result["log_error_bound"]), exact)
        self.assertLess(F(result["log_error_bound"]), exact * (1 + F(1, 10**21)))
        earlier = certify.certificate(data, eps, bound="delayed")
        self.assertEqual(earlier["log_error_bound"], result["delayed_bound_at_order"])
        self.assertLess(F(result["log_upper"]), F(4, 10**39))
        self.assertGreater(F(result["packing_bound_at_order"]), 1)
        for q, k in [(data.choose_q(), 20), (F(1, 2), 41)]:
            self.assertGreater(certify.tail(64, q, k - 1), eps)
            self.assertLessEqual(certify.tail(64, q, k), eps)
        # Large column degrees do not inflate exponents in the certificate.
        star = system([[0, j] for j in range(1, 130)], ["1/4"] * 130)
        self.assertEqual(set(star.packing_profile(F(1, 2))[1]), {1, 64})

    def test_cli(self):
        cmd = [sys.executable, str(ROOT / "src/deletion/certify.py"), "-"]
        raw = '{"rows":[[0,1]], "activities":[0.05, "-1/20"]}'
        process = subprocess.run(
            cmd, text=True, input=raw, capture_output=True, check=True
        )
        self.assert_enclosed(
            system([[0, 1]], ["0.05", "-0.05"]), json.loads(process.stdout), F(1, 10**6)
        )
        plan = subprocess.run(
            [*cmd, "--plan"], text=True, input=raw, capture_output=True, check=True
        )
        self.assertEqual(json.loads(plan.stdout)["status"], "plan")
        self.assertNotIn("log_estimate", json.loads(plan.stdout))
        for bad in ["{", "{}", '{"rows":[],"activities":[1]}']:
            proc = subprocess.run(cmd, text=True, input=bad, capture_output=True)
            self.assertEqual(proc.returncode, 2)
            self.assertEqual(json.loads(proc.stdout)["status"], "inconclusive")


if __name__ == "__main__":
    unittest.main()
