"""Exact probability, threshold, interpolation and role checks."""

from fractions import Fraction as F
import unittest

from src.uniform.bounds import (
    delta_factor,
    exponent,
    meets,
    radius,
    report,
    success_interval,
)
from .cases import (
    costs,
    crossings,
    extension_check,
    flip_check,
    letter_check,
    mixed_check,
    power_check,
    sparse_translates,
    weighted_check,
)


class Thresholds(unittest.TestCase):
    def test_powers(self):
        self.assertEqual(exponent(3), 0)
        self.assertEqual(exponent(4), F(4, 9))
        self.assertEqual(exponent(4, True), F(3, 7))
        self.assertEqual(exponent(5), F(1, 2))
        self.assertEqual(exponent(6), F(13, 20))

    def test_odd_limits(self):
        for product in (False, True):
            self.assertTrue(meets(3, F(0), F(1, 2), product=product))
            self.assertEqual(radius(3, F(3, 4), product=product), (0, 0))
            self.assertEqual(radius(7, product=product), (0, 0))
            self.assertIsNone(radius(3, F(51, 100), product=product))
            self.assertTrue(meets(3, F(1, 4), F(1, 8), product=product))

    def test_even_equality(self):
        d = F(1, 12)
        s = (1 + delta_factor(4, d)) / 2
        for offset, certified in ((0, "4/9"), (F(1, 100), "1/3"), (-F(1, 100), None)):
            row = report(4, d, s + offset)["adaptive"]
            self.assertEqual(row.get("certified_exponent"), certified)
        self.assertFalse(meets(4, F(1, 4), F(0)))
        self.assertTrue(meets(4, F(1, 4), F(1, 1000000)))
        self.assertEqual(delta_factor(6, F(2, 5)), 0)

    def test_rounding(self):
        for r in range(3, 11):
            for d in (F(1, 200), F(1, 10), F(1, 4), F(3, 5)):
                for prod in (False, True) if r % 2 else (False,):
                    a, b = success_interval(r, d, product=prod, places=14)
                    self.assertEqual(b - a, F(1, 10**14))
                    self.assertTrue(meets(r, d, 2 * b - 1, product=prod))
                    self.assertFalse(meets(r, d, 2 * a - 1, product=prod))

    def test_endpoints(self):
        self.assertEqual(
            [x[2] for x in crossings()],
            [729169561, 632097676, 1191661227, 52112868, 40325015, 836538455],
        )

    def test_errors(self):
        with self.assertRaises(ValueError):
            exponent(2)
        with self.assertRaises(ValueError):
            report(3, F(0), F(3, 4))
        with self.assertRaises(ValueError):
            radius(3, F(1, 2))
        with self.assertRaises(ValueError):
            radius(4, product=True)
        with self.assertRaises(ValueError):
            radius(5, places=31)
        with self.assertRaises(ValueError):
            meets(7, -1, 1)


class FiniteModels(unittest.TestCase):
    def test_overlap(self):
        self.assertEqual(costs(6), {"joined": 560, "substitution": 1510})
        self.assertEqual(weighted_check(), [729, 25, "869/432"])
        self.assertEqual(extension_check(), 1024)

    def test_grouping(self):
        self.assertEqual(len(list(sparse_translates())), 4)

    def test_binary(self):
        self.assertEqual(flip_check(), 56320)
        self.assertEqual(mixed_check(), 8)

    def test_larger_alphabet(self):
        self.assertEqual(letter_check(), 11664)

    def test_powers(self):
        self.assertEqual(power_check(), 54)


if __name__ == "__main__":
    unittest.main()
