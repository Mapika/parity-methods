from fractions import Fraction as F
import unittest

from src.odd.bounds import Parameters, Witness, replay, search, threshold, urn, variance
from benchmarks.odd.cases import (
    accepted_seeds,
    grid_check,
    hypergeom_check,
    pool_check,
    score_checks,
    tree_checks,
)


class OddTests(unittest.TestCase):
    def test_threshold(self):
        lo, hi = threshold(3)
        self.assertLessEqual(lo, F(1, 4))
        self.assertGreaterEqual(hi, F(1, 4))
        self.assertLess(threshold(5)[1], F(1, 3))
        self.assertGreater(threshold(7)[0], F(266, 729))
        for r in range(3, 18, 2):
            lo, hi = threshold(r)
            self.assertLess(hi - lo, F(1, 2**70))
            self.assertLess(hi, threshold(r + 2)[0])
            self.assertLess(hi, F(1, 2))

    def test_urn(self):
        for n in range(1, 10):
            for r in range(1, n + 1, 2):
                for a in range(n // 2 + 1):
                    self.assertEqual(urn(n, r, a), hypergeom_check(n, r, a))
        self.assertEqual(urn(10, 3, 7), F(1, 2))

    def test_calibration(self):
        blocks, rate = accepted_seeds()
        self.assertEqual(blocks, 6561)
        self.assertEqual(rate, [F(725, 729), F(728, 729), F(1)])

    def test_moments(self):
        self.assertEqual(pool_check(2, 3, 2), 4096)
        self.assertEqual(pool_check(3, 2, 2), 6561)
        p = Parameters(100, 3, 3, 9)
        self.assertEqual(variance(p, 7), p.B / 7)

    def test_ternary(self):
        self.assertEqual(tree_checks(), 49572)

    def test_grid(self):
        self.assertEqual(grid_check(2), 8100)

    def test_walk(self):
        self.assertEqual(score_checks(), 1956)

    def test_certificate(self):
        p = Parameters(10**6, 2, 5, 10**5)
        s = search(p)
        self.assertEqual(s["upper"], {"radius": 204344, "dimension": 209314})
        for key, w in s["witness"].items():
            self.assertEqual(getattr(replay(p, Witness(**w)), key), s["upper"][key])
        self.assertEqual(search(Parameters(7, 2, 3, 4))["upper"]["dimension"], 0)

    def test_domain(self):
        for args in [(10, 2, 4, 1), (10, 2, 3, 0), (10, 2, 3, 10)]:
            with self.assertRaises(ValueError):
                Parameters(*args)
        with self.assertRaises(ValueError):
            urn(3, 4, 1)
        with self.assertRaises(ValueError):
            threshold(2)
        p = Parameters(10, 3, 5, 1)
        for args in [(1, 1, 1), (0, 4, 1), (1, 3, -1)]:
            with self.assertRaises(ValueError):
                replay(p, Witness(*args))


if __name__ == "__main__":
    unittest.main()
