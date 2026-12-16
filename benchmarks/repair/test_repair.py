"""Deterministic tests of the exact availability formula and random access."""

from itertools import combinations
from math import gcd
from pathlib import Path
import random
import sys
import unittest

from dimension import moment_bound, sieve, small, strict, unitary
from independent import check_rows, polynomial_collisions, rank, valid, weights

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from src.repair import catalog, packing  # noqa: E402
from src.repair.binary import Field  # noqa: E402
from src.repair.packets import four_values  # noqa: E402
from src.repair.spectrum import Packing, counts  # noqa: E402


def sample_slots(n, rng):
    return {0, 1, n // 2, n - 1, n - 2, *(rng.randrange(n) for _ in range(13))}


class Tests(unittest.TestCase):
    def cover(self, p, local=False):
        f = p.field
        slots = {}
        for i in range(p.short if local else p.size):
            row = p.repair(i, local)
            self.assertTrue(valid(row, p.target, f.g, p.d, f.polynomial))
            if local:
                self.assertEqual(len(row), 3)
            for x in row:
                self.assertNotIn(x, slots)
                slots[x] = i
        for helper in range(p.length):
            self.assertEqual(p.lookup(helper, local), slots.get(helper))

    def test_examples(self):
        for g, d in (
            (2, 4),
            (3, 1),
            (3, 2),
            (3, 3),
            (3, 4),
            (3, 5),
            (4, 3),
            (5, 2),
            (5, 3),
            (7, 2),
        ):
            m = 1 << (g * d)
            p = Packing(Field(g), d, m * 7 // 13)
            self.cover(p)
            self.cover(p, True)

    def test_all_targets(self):
        for j in range(64):
            p = Packing(Field(3), 2, j)
            self.assertEqual((p.short, p.size), (9, 15))
            self.cover(p)
            self.check_certificate(2, j)

    def test_alternate_basis(self):
        for polynomial in (0b1011, 0b1101):
            self.cover(Packing(Field(3, polynomial), 3, 420))
        self.cover(Packing(Field(5, 0b101001), 2, 1019))

    def test_five_ray_systems(self):
        f = Field(3)
        for t in combinations(range(8), 4):
            z = four_values(f, t)
            self.assertEqual(len(set(z) - {0}), 4)
            self.assertEqual(z[0] ^ z[1] ^ z[2] ^ z[3], 0)
            a, b, c, d = (f.mul(i, j) for i, j in zip(z, t))
            self.assertEqual(a ^ b ^ c ^ d, 0)

    def test_large_instances(self):
        rng = random.Random(43)
        for g, d in (
            (2, 113),
            (3, 17),
            (3, 114),
            (5, 8),
            (5, 13),
            (7, 89),
            (12, 35),
            (15, 6),
            (19, 51),
            (33, 5),
        ):
            f = Field(g)
            p = Packing(f, d, rng.getrandbits(g * d))
            for local in (True, False):
                n = p.short if local else p.size
                slots = sample_slots(n, rng)
                for i in slots:
                    row = p.repair(i, local)
                    self.assertTrue(valid(row, p.target, g, d, f.polynomial))
                    for x in row:
                        self.assertEqual(i, p.lookup(x, local))
                for _ in range(5):
                    x = rng.randrange(p.length)
                    i = p.lookup(x, local)
                    if i is not None:
                        self.assertIn(x, p.repair(i, local))
            if g == 3:
                for i in slots | sample_slots(p.size, rng):
                    row = packing.repair(d, p.target, i)
                    self.assertTrue(valid(row, p.target, g, d, 11))
                    for x in row:
                        self.assertEqual(i, packing.lookup(d, p.target, x))

    def check_certificate(self, d, j):
        used = {}
        for i in range(packing.number(d)):
            row = packing.repair(d, j, i)
            self.assertTrue(valid(row, j, 3, d, 11))
            self.assertTrue(all(map(packing.check_row, packing.listed_checks(j, row))))
            for x in row:
                self.assertNotIn(x, used)
                used[x] = i
        for x in range(8**d):
            self.assertEqual(used.get(x), packing.lookup(d, j, x))
        rays = set()
        for i in range((8**d - 1) // 7):
            row = packing.local_triple(d, j, i)
            self.assertTrue(valid(row, j, 3, d, 11))
            self.assertTrue(rays.isdisjoint(row))
            rays.update(row)

    def test_templates(self):
        for d, (t, p) in enumerate(((1, 0), (9, 6), (72, 59), (585, 468)), 1):
            sizes = list(map(len, packing.template(d)))
            self.assertEqual((sizes.count(3), sizes.count(5)), (t, p))
            self.check_certificate(d, 1)
        self.check_certificate(5, 19221)
        for d in range(1, 201):
            self.assertEqual(packing.number(d), counts(3, d)[1])

    def test_ranks_and_links(self):
        for g, d in (
            (2, 1),
            (2, 2),
            (2, 3),
            (2, 4),
            (2, 5),
            (3, 1),
            (3, 2),
            (3, 3),
            (4, 2),
            (5, 1),
            (5, 2),
        ):
            f = Field(g)
            expected = 1 + g * d + g * d * (d - 1) // 2
            k, t = weights(g, d, f.polynomial)
            self.assertEqual(k, expected)
            self.assertEqual(3 * t, ((1 << (g * d)) - 1) * (f.q // 2 - 1))
            self.assertEqual(rank(check_rows(g, d, f.polynomial)), f.q**d - k)

    def test_scalar_characters(self):
        for d in range(7, 37):
            expected = [[(i, i + 6, i + 12), (i + 3, i + 9, i + 15)] for i in range(3)]
            self.assertEqual(polynomial_collisions(d), expected if d == 18 else [])

    def test_dimension_bound(self):
        self.assertEqual(list(sieve()), [
            (4, 1, 2, 4), (7, 2, 3, 8), (8, 3, 3, 8), (10, 2, 4, 16),
            (15, 6, 4, 16), (16, 1, 6, 61), (16, 3, 5, 31), (16, 7, 4, 16),
            (28, 1, 8, 190), (28, 2, 7, 127), (28, 5, 6, 64),
        ])
        cases = list(small())
        self.assertEqual(
            [(m, lam, k) for m, lam, k in cases if not strict(m, k)],
            [(4, 1, 3), (16, 1, 7)],
        )
        self.assertEqual([moment_bound(m, 3) for m in (32, 64)], [8, 11])
        bounds = []
        for q, m, lam, k in unitary():
            self.assertEqual(lam, q * q - 1)
            self.assertTrue(strict(m, k))
            bounds.append(k)
        self.assertEqual(bounds, [9, 11, 13, 15, 16, 20])
        weights = [w for w in range(60, 89) if w * (176 - w) % 7 == 0]
        self.assertEqual(min(weights), 63)
        self.assertLessEqual(moment_bound(176, 6, (50, 1)), 16)

    def test_dimensions(self):
        # Enumerate spacings in the two families directly. Compare their union
        # with the closed formula in the fixed-geometry corollary.
        for D in range(2, 27):
            expected = set()
            for e in ({D, D // 2} if D % 2 == 0 else {D}):
                for mask in range(1 << (e // 2)):
                    J = [j for j in range(1, e // 2 + 1) if mask & (1 << (j - 1))]
                    g = gcd(e, *J)
                    if g == 1:
                        continue
                    scale = D // e
                    extra = sum(scale * D // (2 if 2*j == e else 1) for j in J)
                    for u in ((0,) if D == e else range(1, e)):
                        r = 1 << (D - u if u and not J else g)
                        expected.add((1 + D + extra + u, r // 2 - 1))
            rows = list(catalog.length(1 << D))
            self.assertEqual(expected, {(x.k, x.pair_count) for x in rows}, D)
            self.assertEqual(len(expected) + (D == 6), len(rows))
            smallest = next(i for i in range(2, D + 1) if D % i == 0)
            full = 1 + D + D * (D // smallest - 1) // 2
            self.assertEqual(max(x.k for x in rows), full)

    def test_parameters(self):
        self.assertEqual([m for m in range(1, 65) if list(catalog.length(m))],
                         [4, 7, 8, 10, 15, 16, 28, 31, 32, 36, 63, 64])
        self.assertEqual(sorted((x.k, x.pair_count) for x in catalog.length(28)),
                         [(7, 5), (9, 1)])
        self.assertEqual(sorted((x.three, x.unrestricted) for x in catalog.length(64)
                                if (x.k, x.pair_count) == (10, 3)), [(9, 15), (18, 19)])
        for m in (7, 10, 15, 28, 36, 120, 136):
            for x in catalog.length(m):
                self.assertLessEqual(x.three, x.unrestricted)
                self.assertLessEqual(3 * x.three + 5 * (x.unrestricted - x.three), m - 1)
        self.assertEqual([catalog.bent_classes(6, i) for i in range(1, 7)], [1, 4, 7, 4, 1, 1])
        self.assertEqual([catalog.bent_classes(3, i) for i in range(1, 4)], [1, 1, 2])
        for args in ((0, 0), (3, 0), (3, 4)):
            with self.assertRaises(ValueError):
                catalog.bent_classes(*args)

    def test_invalid(self):
        for args in ((1, 2), (0, 1), (3, 0), (2, -1)):
            with self.assertRaises(ValueError):
                counts(*args)
        with self.assertRaises(ValueError):
            Field(3, 9)
        with self.assertRaises(ValueError):
            Packing(Field(3), 2, 64)
        p = Packing(Field(3), 2)
        for i in (-1, p.size):
            with self.assertRaises(IndexError):
                p.repair(i)
        with self.assertRaises(IndexError):
            p.repair(p.short, True)
        with self.assertRaises(ValueError):
            p.lookup(p.length)
        with self.assertRaises(ValueError):
            packing.scale(2, -1)
        with self.assertRaises(ValueError):
            packing.repair(0, 0, 1)


if __name__ == "__main__":
    unittest.main()
