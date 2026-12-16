"""Independent exact tests for the sampling construction and its CLI."""

import itertools
import json
import math
import random
import subprocess
import sys
import unittest
from collections import Counter
from fractions import Fraction as F
from functools import cache
from pathlib import Path
from unittest.mock import patch

from cases import exhaustive

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "src/deletion"))
from certify import System  # noqa: E402
from count import (  # noqa: E402
    Gaussian,
    Interpolation,
    RadialModel,
    build_model,
    lagrange_weights,
    count,
    norm_ceiling,
    parameters,
    poisson_one,
    product,
    rounded,
)
from draw import Choice, Deletion, Work, Uniform, reduce_checks  # noqa: E402
from perfect import SpinSampler, binary_parts, uniform_kernel  # noqa: E402
from randomized import log_enclosure, log_estimate  # noqa: E402


def load(name):
    system = System.from_json(
        json.loads((ROOT / "examples" / f"{name}.json").read_text())
    )
    return system.rows, [F(w, system.denominator) for w in system.weights]


def direct(rows, weights):
    """The exact sum by nullspace elimination, independent of the sampling tree."""
    return sum(exhaustive(rows, weights, len(weights))[1])


def coefficient_check(model, order):
    """Integrate every branch probability through the cutoff, without RNG.

    Compute both signs separately so opposite paths cannot conceal an invalid
    degree support. Products are independent convolutions, and a single
    survival factor is applied at the end of the entire path.
    """

    @cache
    def law(state, budget):
        total = Counter()
        table = model.moves(state)
        assert table.mass <= 1
        for p, (phase, charge, children) in table.items:
            if charge > budget:
                continue
            current = Counter({(charge, phase): p})
            for child in children:
                combined = Counter()
                for (i, sign), first in current.items():
                    for (j, second_sign), second in law(child, budget - i).items():
                        combined[i + j, sign * second_sign] += first * second
                current = combined
            total.update(current)
        assert all(p > 0 for p in total.values()) and sum(total.values()) <= 1
        return total

    rows = [
        [j for j in range(len(model.columns)) if mask >> j & 1] for mask in model.rows
    ]
    derivative, _ = exhaustive(rows, model.weights, order)
    answer = [F(0)] * (order + 1)
    if model.prefix:
        answer[2] = model.constant
    for mass, j in model.selector.items:
        start = model.starts[j]
        for (degree, sign), probability in law(j, order).items():
            assert degree >= model.initial[j][2].bit_count() + 1
            if degree > model.prefix:
                answer[degree] += mass * sign * probability * F(start, degree)
    expected = [v * F(1, k) for k, v in enumerate(derivative, 1)]
    if any((u.real, u.imag) != (v.real, v.imag) for u, v in zip(answer[1:], expected)):
        raise AssertionError((answer[1:], expected))
    return law.cache_info().currsize


def spin_law(rows, weights):
    law = {}
    for sample in itertools.product((-1, 1), repeat=len(rows)):
        value = F(1)
        for j, weight in enumerate(weights):
            parity = math.prod(sample[i] for i, row in enumerate(rows) if j in row)
            value *= 1 + weight * parity
        law[sample] = value
    total = sum(law.values())
    return {s: v / total for s, v in law.items()}


def word_law(rows, weights):
    law = {}
    for word in range(1 << len(weights)):
        if all(sum(word >> j & 1 for j in row) % 2 == 0 for row in rows):
            law[word] = math.prod(
                (w for j, w in enumerate(weights) if word >> j & 1), start=F(1)
            )
    total = sum(law.values())
    return {s: v / total for s, v in law.items() if v}


class Fixed:
    def __init__(self, value):
        self.value = value

    def randrange(self, size):
        assert self.value < size
        return self.value


class SamplingTests(unittest.TestCase):
    def test_complex_phases(self):
        for x in [F(-13, 7), F(-1, 23), F(0), F(3, 5), F(7, 9)]:
            for grid in [1, 7, 24]:
                draws = [rounded(x, grid, Fixed(i)) for i in range(x.denominator)]
                self.assertEqual(sum(draws) / len(draws), x)
                self.assertLess(max(abs(v - x) for v in draws), F(1, grid))
        self.assertEqual(norm_ceiling(Gaussian(F(3, 10), F(2, 5)), 1), F(1, 2))
        w = Gaussian(F(-1, 4), F(1, 6))
        for precision in range(1, 64):
            upper = norm_ceiling(w, precision)
            self.assertGreater(upper**2, w.squared())
            self.assertLess((upper - F(1, 2**precision)) ** 2, w.squared())
        data = json.loads((ROOT / "examples/complex.json").read_text())
        model = build_model(data)
        self.assertEqual(
            direct(data["rows"], model.weights), Gaussian(F(127, 120), F(-7, 60))
        )
        coefficient_check(model, 8)
        # Non-square radii, contractions, and an independent scalar factor.
        data = {
            "rows": [[0, 1], [1, 2, 3]],
            "activities": [
                ["1/5", "1/6"],
                ["1/4", 0],
                ["1/8", "-1/9"],
                ["1/12", "1/14"],
                [-1, "1/5"],
            ],
        }
        with self.assertRaises(ValueError):
            build_model(data)
        data["activities"][-1] = ["-1/4", "1/5"]
        model = build_model(data, envelope_bits=16)
        weights = [Gaussian(F(r), F(i)) for r, i in data["activities"]]
        self.assertEqual(
            model.factor * direct([[0, 1, 2]], model.weights),
            direct(data["rows"], weights),
        )
        coefficient_check(model, 7)

    def test_radial_interpolation(self):
        # Without a floating calculation, check that every monomial of the
        # possible degree is reproduced and that the stated mass bound holds.
        for m in (1, 2, 3, 5, 12, 31):
            for h in (64, 128, 1049):
                masses = list(lagrange_weights(m, h))
                self.assertEqual(len(masses), m + 1)
                self.assertLessEqual(sum(masses), F(h + 4, h - 2))
                denominator = h * m * (1 + h * m**2)
                nodes = [1 - F(1 + h * i**2, denominator) for i in range(m + 1)]
                for d in range(m + 1):
                    self.assertEqual(
                        sum(
                            (-1) ** i * p * nodes[i] ** d for i, p in enumerate(masses)
                        ),
                        1,
                    )
                self.assertLessEqual(
                    (sum(masses) / (1 - F(4, h))) ** 2, 1 / (1 - F(20, h))
                )

        # A non-dyadic boundary is closer than a fixed 256-bit modulus grid.
        # Contract the pair and extract the almost-vanishing factor first.
        near = F(1, 2**512)
        data = {
            "rows": [[0, 1, 2], [2, 3]],
            "activities": [
                [F(3, 7) - near, near],
                F(2, 5),
                F(-2, 5),
                F(3, 4),
                near - 1,
            ],
        }
        model = build_model(data)
        self.assertIsInstance(model, RadialModel)
        self.assertEqual(model.factor, Gaussian(near, F(0)))
        poly = Interpolation(model, 128)
        z = direct(model.rows, model.weights)
        self.assertEqual(z, Gaussian(F(22, 25)) + model.weights[0] / 10)
        values = []
        for i, w in enumerate(model.weights):
            self.assertLessEqual(poly.radii[i] ** 2, w.squared())
            self.assertGreaterEqual(
                poly.radii[i] ** 2, w.squared() * poly.scale(0) ** 2
            )
        for mass, i in poly.selector.items:
            node = poly.point(i)
            value = direct(model.rows, node.weights)
            values.append(mass * (-1) ** i * value)
            self.assertLessEqual(value.squared(), z.squared() / (1 - F(4, 128)) ** 2)
        self.assertEqual(sum(values), z)
        answer = count(model, random.Random(1601), single=True)
        self.assertIn("interpolation", answer)
        self.assertEqual(answer["relative_variance_upper"], 1)
        data["activities"][0] = [F(3, 5), F(1, 6)]
        with self.assertRaises(ValueError):
            count(build_model(data), None, plan=True)

    def test_walsh_obstruction(self):
        rows, weights = load("tetrahedron")
        system = System.from_json({"rows": rows, "activities": weights})
        self.assertTrue(system.admissible(F(1)))
        self.assertFalse(system.admissible(F(1), strict=True))
        law = spin_law(rows, weights)
        for i in range(4):
            conditional = {}
            for x in itertools.product((-1, 1), repeat=3):
                plus = law[x[:i] + (1,) + x[i:]]
                minus = law[x[:i] + (-1,) + x[i:]]
                conditional[x] = (plus - minus) / (plus + minus)
            coefficients = []
            for mask in range(8):
                coefficients.append(
                    sum(
                        p * math.prod(y for k, y in enumerate(x) if (mask >> k) & 1)
                        for x, p in conditional.items()
                    )
                    / 8
                )
            self.assertEqual(sum(map(abs, coefficients)), F(275227, 263263))
            self.assertEqual(coefficients[7], F(-24000, 263263))

    def test_products(self):
        rng = random.Random(1601)
        samples = [poisson_one(rng) for _ in range(10000)]
        self.assertLess(abs(sum(samples) - 10000), 400)
        for name in ("complex", "tetrahedron", "saturated", "boundary", "parity"):
            data = json.loads((ROOT / "examples" / f"{name}.json").read_text())
            model = build_model(data)
            truth = direct(data["rows"], model.weights)
            rate, repeats = parameters(model, F(1, 4), F(1, 50), True)
            self.assertEqual(repeats, 1)
            work = Work()
            values = [product(model, rate, rng, work) for _ in range(800)]
            if not any(w.imag for w in model.weights):
                self.assertTrue(all(v > 0 for v in values))
            estimate = sum(values) * F(1, len(values))
            difference = estimate - truth
            # This seeded check exercises the arithmetic, not the proof.
            self.assertLess(
                difference.real**2 + difference.imag**2,
                (truth.real**2 + truth.imag**2) / 100,
            )
            result = count(model, rng, epsilon=F(1, 4))
            r, i = map(F, result["estimate"])
            self.assertLess(
                (truth.real - r) ** 2 + (truth.imag - i) ** 2,
                (truth.real**2 + truth.imag**2) / 16,
            )
        cmd = [sys.executable, str(ROOT / "src/deletion/count.py"), "-"]
        raw = '{"rows": [], "activities": [["1/4", "-1/3"]]}'
        deterministic = json.loads(subprocess.check_output(cmd, text=True, input=raw))
        self.assertEqual(deterministic["expected_draws"], 0)
        self.assertEqual(
            deterministic["exact_product_hex"], [["0x5", "0x4"], ["-0x1", "0x3"]]
        )
        for bad in [
            "{}",
            '{"rows": [], "activities": [[1]]}',
            '{"rows": [], "activities": [["1/2", "1"]]}',
        ]:
            self.assertEqual(
                subprocess.run(
                    cmd, text=True, input=bad, capture_output=True
                ).returncode,
                2,
            )

    def test_jump_matches_all_skips(self):
        # Distinct signed activities, holes in a row, and a second packed pivot.
        model = Deletion(
            [list(range(0, 27, 2)), [1, 3, 5, 7], list(range(9, 26, 2))],
            [F((-1) ** j * (1 + j % 4), 100) for j in range(27)],
        )
        for deleted in (0, 1 << 10, (1 << 0) | (1 << 12) | (1 << 18)):
            state = (deleted, 3, 3)
            cap = model.tangent(0, model.rows[0] & ~deleted)
            active, remaining, skipped = state, F(1), 0
            while remaining:
                choices = {move: p for p, move in model.moves(active).items}
                skip = next((move for move in choices if move[1] == 0), None)
                p = choices.get(skip, 0)
                # Select a point in the interior of this exact interval. The
                # fork-versus-switch odds must agree for each reachable j.
                midpoint = cap * remaining * (1 + p) / 2
                for expected, probability in choices.items():
                    if expected == skip:
                        continue
                    fork = len(expected[2]) == 2
                    work = Work()
                    with (
                        patch("draw.Uniform") as uniform,
                        patch("draw.coin", return_value=fork) as toss,
                    ):
                        uniform.return_value.below.side_effect = lambda t: midpoint < t
                        self.assertEqual(model.jump(state, None, work), expected)
                        self.assertEqual(uniform.call_args.args[1], cap)
                        fork_prob = toss.call_args.args[1]
                        self.assertEqual(
                            (1 - p) * (fork_prob if fork else 1 - fork_prob),
                            probability,
                        )
                        self.assertEqual(work.skipped, skipped)
                remaining *= p
                if skip:
                    active = skip[2][0]
                    skipped += 1
        # The same uniform bits must be reused for every comparison.
        point = Uniform(Fixed(1 << 31), F(3, 4))
        self.assertTrue(point.below(F(2, 5)))
        self.assertFalse(point.below(F(3, 8)))
        self.assertFalse(point.below(F(1, 3)))
        self.assertTrue(point.below(F(1, 2)))

    def test_worked_branch(self):
        rows, weights = load("boundary")
        model = Deletion(rows, weights, prefix=0)
        self.assertEqual(model.delta, [F(7, 22), F(2, 7), F(1, 4)])
        self.assertEqual(model.costs, [F(7, 15), F(2, 5), F(1, 3)])
        skip, switch, fork = model.moves(model.initial[0]).items
        self.assertEqual(
            [skip[0], switch[0], fork[0]], [F(11, 28), F(11, 21), F(1, 12)]
        )
        self.assertEqual(switch[1], (1, 1, ()))
        self.assertEqual(model.moves(skip[1][2][0]).items, [(1, (-1, 1, ()))])
        value = model.costs[0] * (1 - model.delta[0]) * (switch[0] - skip[0])
        self.assertEqual(value, F(1, 24))
        self.assertEqual(direct(rows, weights), F(23, 24))

    def test_choice(self):
        table = Choice([(F(1, 4), "left"), (F(1, 3), "right")], total=1)
        self.assertEqual(
            Counter(table.draw(Fixed(i)) for i in range(12)),
            Counter({"left": 3, "right": 4, None: 5}),
        )
        with self.assertRaises(ArithmeticError):
            Choice([(F(2, 3), 1), (F(1, 2), 2)], total=1)

    def test_reduction_and_decision_trees(self):
        rng = random.Random(16122026)
        for case in range(80):
            m = rng.randint(3, 10)
            weights = [F(rng.randint(-6, 6), 60) for _ in range(m)]
            rows = [
                rng.sample(range(m), rng.randint(1 + 2 * (case % 2), min(6, m)))
                for _ in range(rng.randint(0, 7))
            ]
            reduced, active, factor = reduce_checks(rows, weights)
            with self.subTest(case=case):
                self.assertEqual(
                    direct(rows, weights), factor * direct(reduced, active)
                )
                self.assertTrue(all(len(row) >= 3 for row in reduced))
                model = Deletion(rows, weights, prefix=2 * (case % 2))
                coefficient_check(model, 6)
                work = Work()
                for _ in range(10):
                    model.trial(rng, work, 6)
                self.assertLessEqual(work.decisions, 10 * (len(active) + 1) * 7)

    def test_saturated_signed_and_pinned(self):
        for name in ("triangle", "parity", "saturated", "boundary", "tetrahedron"):
            rows, weights = load(name)
            with self.subTest(name=name):
                for prefix in (0, 2):
                    coefficient_check(Deletion(rows, weights, prefix=prefix), 10)
                for k in range(len(rows) + 1):
                    for pinned in itertools.product((-1, 1), repeat=k):
                        y = [
                            w * math.prod(pinned[i] for i in range(k) if j in rows[i])
                            for j, w in enumerate(weights)
                        ]
                        model = Deletion(rows[k:], y)
                        self.assertEqual(
                            model.factor
                            * direct(
                                [
                                    [
                                        j
                                        for j in range(len(model.weights))
                                        if mask >> j & 1
                                    ]
                                    for mask in model.rows
                                ],
                                model.weights,
                            ),
                            direct(rows[k:], y),
                        )
                        coefficient_check(model, 5)

    def test_log_error_accounting(self):
        rng = random.Random(12345)
        for name in ("boundary", "tetrahedron", "parity"):
            rows, weights = load(name)
            truth, uncertainty = log_enclosure(direct(rows, weights), 25)
            model = Deletion(rows, weights)
            result = log_estimate(model, rng, epsilon=F(1, 25), failure=F(1, 1000000))
            self.assertLessEqual(F(result["log_radius_upper"]), F(1, 25))
            # Seeded smoke check, separate from the exact coefficient identities.
            self.assertLessEqual(F(result["log_lower"]), truth - uncertainty)
            self.assertGreaterEqual(F(result["log_upper"]), truth + uncertainty)
            self.assertEqual(sum(result["outcomes"].values()), result["trials"])
            plan = log_estimate(model, rng, trials=100, cutoff=9, plan=True)
            self.assertLessEqual(model.bias(9), F(plan["cutoff_bias_upper"]))
            self.assertLessEqual(
                2 * model.scale**2 * F(23, 5) / 100,
                F(plan["sampling_error_upper"]) ** 2,
            )
            with self.assertRaises(ValueError):
                log_estimate(model, rng, epsilon=F(1, 10**6), cutoff=4)
        nearly_one = 1 - F(1, 2**400)
        for v in (1 - nearly_one, 1 + nearly_one, F(16, 7), F(1), F(3, 4)):
            k, u = binary_parts(v)
            self.assertTrue(1 <= u < 2)
            self.assertEqual(v, F(2) ** k * u)
        model = Deletion([[1, 2]], [-nearly_one, nearly_one, -nearly_one])
        self.assertEqual(model.factor, (1 - nearly_one) * (1 - nearly_one**2))
        result = log_estimate(model, rng, epsilon=F(1, 10**10))
        self.assertEqual(result["status"], "deterministic")
        self.assertEqual(result["trials"], 0)

    def test_thinning_and_uniform_kernel_exact(self):
        # Integrate the complete second stage over spins, thinnings, and every
        # draw of the free bits. This includes redundant checks and free columns.
        for rows, weights in [
            load("saturated"),
            load("tetrahedron"),
            ([[0, 1], [1, 2], [0, 2], []], [F(1, 4), F(1, 5), F(1, 2), F(2, 3)]),
        ]:
            masks = [sum(1 << j for j in row) for row in rows]
            result = Counter()
            for spin, p in spin_law(rows, weights).items():
                law = {0: p}
                for j, w in enumerate(weights):
                    if math.prod(s for s, row in zip(spin, rows) if j in row) == -1:
                        continue
                    a = 2 * w / (1 + w)
                    law = {
                        key: mass
                        for mask, q in law.items()
                        for key, mass in [(mask, q * (1 - a)), (mask | (1 << j), q * a)]
                    }
                for allowed, q in law.items():
                    n = 1 << allowed.bit_length()
                    for r in range(n):
                        result[uniform_kernel(Fixed(r), masks, allowed)] += q / n
            self.assertEqual(dict(result), word_law(rows, weights))

    def test_spin_draws(self):
        rows, weights = load("saturated")
        weights[0] *= -1
        sampler = SpinSampler(rows, weights)
        rng = random.Random(1700)
        work = Work()
        n = 6000
        counts = Counter(tuple(sampler.spin_sample(rng, work)[0]) for _ in range(n))
        self.assertGreater(work.steps, 0)
        for spin, probability in spin_law(rows, weights).items():
            self.assertLess(abs(F(counts[spin], n) - probability), F(1, 40))
        with self.assertRaises(ValueError):
            sampler.word_sample(rng, work)

    def test_cli(self):
        cmd = [sys.executable, str(ROOT / "src/deletion/randomized.py")]
        for mode, flags in [("log", ["--trials", "100"]), ("spins", []), ("words", [])]:
            full = [
                *cmd,
                mode,
                str(ROOT / "examples/saturated.json"),
                "--seed",
                "123",
                *flags,
            ]
            first = subprocess.check_output(full)
            self.assertEqual(first, subprocess.check_output(full))
            self.assertEqual(json.loads(first)["status"], "diagnostic")
        for mode, args, data in [
            ("words", [], {"rows": [], "activities": ["-1/4"]}),
            ("spins", [], {"rows": [[0, 1, 2]], "activities": ["0.42"] * 3}),
            ("spins", ["--count", "0"], {"rows": [], "activities": []}),
            ("log", ["--cutoff", "1"], {"rows": [], "activities": []}),
            ("log", ["--failure", "0"], {"rows": [], "activities": []}),
        ]:
            proc = subprocess.run(
                [*cmd, mode, "-", *args],
                input=json.dumps(data),
                capture_output=True,
                text=True,
            )
            self.assertEqual(proc.returncode, 2)
            self.assertEqual(json.loads(proc.stdout)["status"], "inconclusive")


if __name__ == "__main__":
    unittest.main()
