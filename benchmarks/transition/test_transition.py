"""Deterministic tests of the homogeneous imaginary-activity reduction."""

from fractions import Fraction as F
import io
import json
import itertools
from math import prod
from pathlib import Path
import sys
import unittest

from independent import (
    exact_expansion,
    linear_forms,
    sphere,
    sum_products,
    tree_message,
)
from trees import bracket, tree
from nearest import certificate, histogram, sign as polynomial_sign

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "src/transition"))
from compile import Circuit, Logical, Plan, Planar, gap_circuit, terms  # noqa: E402
from gadgets import Matrix, amplify, synthesize  # noqa: E402
from window import Window, cnf_cost, calibrate, root_interval  # noqa: E402


def signed_count(circuit):
    """Enumerate all primary inputs including b, then follow both gate outputs."""
    inputs = circuit.variables - len(circuit.constraints) + 1
    total = 0
    for start in range(1 << inputs):
        word = start
        for position, gate in enumerate(circuit.constraints[:-1], inputs):
            matching = [
                word | (x << position)
                for x in range(2)
                if gate.holds(word | (x << position))
            ]
            assert len(matching) == 1
            word = matching[0]
        if circuit.constraints[-1].holds(word):
            total += (-1) ** (word & 1)
    return total


def example(value):
    circuit = Circuit(2)
    circuit.require((0, 1), lambda b, x: b == value or x == 1)
    return Logical(circuit)


def evaluate(logical):
    forms, dimension = linear_forms(logical.rows, len(logical.weights))
    assert dimension == logical.free
    return sum_products(forms, [(F(1), y) for y in logical.weights]) / logical.scale


class PredicateTests(unittest.TestCase):
    def test_every_gate(self):
        count = 0
        for size in (1, 2, 4, 8):
            for table in itertools.product((0, 1), repeat=size):
                count += 1
                exponents = dict(terms(table))
                self.assertTrue(all(abs(e) <= 8 for e in exponents.values()))
                for word in range(2 * size):
                    exponent = sum(
                        e for s, e in exponents.items() if (s & word).bit_count() % 2
                    )
                    self.assertEqual(exponent, -8 * table[word % size] * (word // size))
        self.assertEqual(count, 278)

    def test_comparators_and_linear_systems(self):
        for n in range(4):
            cnf = {"variables": n, "clauses": [list(range(1, n + 1))]}
            for h in range(2**n + 1):
                circuit = gap_circuit(cnf, h)
                expected = 2 * (2**n - 1 - h) - 1
                self.assertEqual(signed_count(circuit), expected)
                self.assertEqual(evaluate(Logical(circuit)), expected)

    def test_literals(self):
        for clauses, count in (
            ([], 4),
            ([[]], 0),
            ([[2, -2, 2]], 4),
            ([[1, 1], [-1]], 0),
            ([[1, -2], [2]], 1),
        ):
            for h in (0, 1, 4):
                circuit = gap_circuit({"variables": 2, "clauses": clauses}, h)
                self.assertEqual(signed_count(circuit), 2 * (count - h) - 1)

    def test_invalid_inputs(self):
        for cnf in (
            None,
            {},
            {"variables": 1, "clauses": [[0]]},
            {"variables": 1, "clauses": [[2]]},
            {"variables": -1, "clauses": []},
        ):
            with self.assertRaises(ValueError):
                gap_circuit(cnf, 0)
        with self.assertRaises(ValueError):
            gap_circuit({"variables": 1, "clauses": []}, 3)
        for t, width in ((0, 3), (1, 3), (F(2, 5), 3), (F(1, 4), 4), (F(5, 7), 2)):
            with self.assertRaises(ValueError):
                amplify(t, width)

    def test_routing(self):
        for value in (0, 1):
            logical = example(value)
            planar = Planar(logical)
            self.assertGreater(planar.swaps, 0)
            self.assertEqual(sphere(planar), 1)
            for x in range(1 << logical.free):
                word = planar.extend(x)
                for row in planar.rows:
                    self.assertEqual(sum(word >> j & 1 for j in row) % 2, 0)
                self.assertEqual(word % (1 << len(logical.weights)), logical.extend(x))
            self.assertEqual(evaluate(planar), 1 - 2 * value)


class RealizationTests(unittest.TestCase):
    def test_small_trees(self):
        for depth in range(1, 5):
            data = bracket(depth)
            matrix = tree(depth)
            self.assertEqual(matrix.columns, data["columns"])
            for side, sign in (("lower", 1), ("upper", -1)):
                x, y = tree_message(matrix.rows, matrix.columns, F(data[side]), width=3)
                self.assertGreater(sign * (x + y), 0)

    def test_direct_sum(self):
        # Independent check of the Gaussian integer contraction by enumerating
        # the 2^10 possible supports of the depth-one tree.
        matrix = tree(1)
        for t in (F(1, 2), F(2, 3), F(5, 4)):
            x, y = tree_message(matrix.rows, matrix.columns, t, width=3)
            for bit, total in enumerate((x, y)):
                count = 0
                for word in range(bit, 1 << matrix.columns, 2):
                    if any(sum(word >> j & 1 for j in row) % 2 for row in matrix.rows):
                        continue
                    size = word.bit_count()
                    self.assertEqual(size % 2, 0)
                    count += (-1) ** (size // 2) * t**size
                self.assertEqual(F(total, t.denominator**matrix.columns), count)

    def test_arms_and_corrections(self):
        for t, width in ((F(1, 2), 3), (F(5, 7), 3), (F(3, 10), 4), (F(4, 3), 3)):
            arm = amplify(t, width)
            if t == F(1, 2):
                self.assertEqual((arm.gain, arm.size), (F(48, 17), 14))
            for w in (F(-1), F(1, 256), F(1), F(256)):
                chain = synthesize(arm, w, 12, 4)
                self.assertAlmostEqual(chain.effective / w, 1, delta=F(1, 2**12))
                self.assertLessEqual(chain.effective / w, 1)
                matrix = Matrix()
                chain.emit(matrix)
                self.assertEqual(
                    (matrix.columns, len(matrix.rows)), (chain.size, chain.checks)
                )
                x, y = tree_message(
                    matrix.rows, matrix.columns, t, width=width, ports=4
                )
                self.assertGreater(x, 0)
                self.assertEqual(F(y, x), chain.effective)

    def test_dyadic_gain_rounding(self):
        for t, width in ((F(5, 12), 3), (F(21, 50), 3)):
            arm = amplify(t, width)
            self.assertGreater(arm.gain.denominator.bit_length(), 128)
            for sign in (-1, 1):
                chain = synthesize(arm, sign, 10, 5)
                self.assertTrue(1 - F(1, 2**10) <= sign * chain.effective <= 1)

    def test_complete_reduction(self):
        for t in (F(5, 7), F(4, 3)):
            for value in (0, 1):
                logical = example(value)
                plan = Plan(logical, amplify(t, 3), spacing=3)
                ratio = (
                    exact_expansion(plan.expand(), len(logical.rows), t, 3)
                    / logical.scale
                )
                self.assertLess(abs(ratio - (1 - 2 * value)), F(1, 64))

    def test_stream(self):
        plan = Plan(Planar(example(1)), amplify(F(5, 7), 3), spacing=5)
        matrix = plan.expand()
        stream = io.StringIO()
        plan.write(stream)
        data = json.loads(stream.getvalue())
        self.assertEqual(data["rows"], matrix.rows)
        self.assertEqual(data["activities"], [[0, "5/7"]] * matrix.columns)

    def test_elimination(self):
        logical = example(0)
        weights = list(enumerate(range(1, len(logical.weights) + 1), 2))
        expected = 0
        for x in range(1 << logical.free):
            word = logical.extend(x)
            expected += prod(pair[word >> j & 1] for j, pair in enumerate(weights))
        forms, _ = linear_forms(logical.rows, len(weights))
        self.assertEqual(sum_products(forms, weights), expected)


class SelectorTests(unittest.TestCase):
    def test_quadratic_costs(self):
        for size in range(5):
            for clause in itertools.product((1, -1, 2, -2), repeat=size):
                cost = cnf_cost({"variables": 2, "clauses": [list(clause)]})
                for start in range(4):
                    valid = any((start >> (abs(j) - 1) & 1) == (j > 0) for j in clause)
                    values = [
                        cost.value(start | (extra << 2))
                        for extra in range(1 << (cost.free - 2))
                    ]
                    self.assertGreaterEqual(min(values), 0)
                    self.assertEqual(values.count(0), int(valid))
                    self.assertTrue(all(v % 2 == 0 for v in values))

    def test_four_crossings(self):
        for n in range(1, 6):
            cost = cnf_cost(
                {"variables": n, "clauses": [list(range(1, n + 1)), [-n, 1]]}
            )
            plan = Window(cost, 1)
            r = plan.rails
            self.assertEqual(sphere(r), 1)
            self.assertEqual(r.swaps, 2 * cost.free * (cost.free - 1))
            forms, k = linear_forms(r.rows, len(r.weights))
            self.assertEqual(k, cost.free + 1)
            for x in range(1 << k):
                bits = [(form & x).bit_count() % 2 for form in forms]
                self.assertEqual([bits[j] for j in r.selectors], [bits[0]] * cost.free)
                if bits[0]:
                    word = sum(bits[3 * j + 1] << j for j in range(cost.free))
                    self.assertEqual(
                        sum(b * w for b, w in zip(bits, r.weights)),
                        r.base + cost.value(word),
                    )

    def test_blind_decoding(self):
        for clauses in (
            [[]],
            [[1], [-1]],
            [[1], [-2]],
            [[1, -2], [2]],
            [[1]],
            [[2, 2]],
            [[1, -2]],
            [[1, -1]],
            [],
        ):
            cnf = {"variables": 2, "clauses": clauses}
            decoded = certificate(cnf, 1, 2, F(11, 20))["rounded_count"]
            expected = sum(
                all(
                    any(bool(word >> (abs(lit) - 1) & 1) == (lit > 0) for lit in clause)
                    for clause in clauses
                )
                for word in range(4)
            )
            self.assertEqual(decoded, expected, cnf)

    def test_asymptotic_padding(self):
        cnf = {"variables": 2, "clauses": [[1, -2], [2]]}
        for regime, bits, checks in (("binary", 45303, 23455), ("flat", 12919, 7263)):
            plan = Window.padded(cnf, regime)
            self.assertGreaterEqual(plan.columns - plan.core_bits, 7 * plan.core_bits)
            self.assertGreaterEqual(plan.length, 49)
            self.assertEqual((plan.columns, plan.checks), (bits, checks))
            self.assertEqual(plan.expand().degrees(), (3, plan.arms + 1))
            t = calibrate(plan, 1)
            self.assertGreater((1 + t) ** 2, 2)
            scale = t.denominator << 200
            lo, hi = root_interval(plan, t.numerator << 200, scale)
            self.assertGreater(lo, scale)
            self.assertLess(hi, 2 * scale)
            # Direct powers, independent of the calibration interval arithmetic.
            for x in [F(lo, scale), F(hi, scale)]:
                self.assertLess(
                    abs((x - 1 / x) / (2 * t**plan.exponent) - F(3, 2)), F(1, 512)
                )

    def test_both_sides_of_the_count(self):
        for clauses, count in (([], 2), ([[]], 0), ([[1]], 1), ([[1], [-1]], 0)):
            plan = Window(cnf_cost({"variables": 1, "clauses": clauses}), 1)
            weights = histogram(plan.expand())
            coefficients = [(-1) ** i * v for i, v in enumerate(weights[::2])]
            for h in range(3):
                t = calibrate(plan, h)
                self.assertEqual(
                    polynomial_sign(coefficients, t), 1 if count > h else -1
                )


if __name__ == "__main__":
    unittest.main()
