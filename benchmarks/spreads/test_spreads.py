"""Independent identities for the rank and reconstruction tools."""

import json
from itertools import combinations
from pathlib import Path
import unittest

from src.spreads.binary import (
    Span,
    boundary,
    exceptional,
    field_spread,
    line,
    omega,
    rank,
    shear,
    wedge,
)
from src.spreads.bounds import counts
from src.spreads.recover import recover

ROOT = Path(__file__).resolve().parents[2]


class Spreads(unittest.TestCase):
    def test_sizes(self):
        for d in range(2, 9):
            for q in (2, 3, 4, 5, 7, 8, 9, 16, 25, 27, 125):
                row = counts(q, d)
                full = sum(q ** (2 * i) for i in range(d))
                self.assertEqual(full, row["full_spread"])
                self.assertEqual(full + 1, row["max_at_rank_plus_one"])
                self.assertEqual(
                    full - row["max_in_field_spread_at_rank_minus_one"],
                    q ** (2 * d - 3) * (q - 1),
                )
                self.assertLessEqual(
                    row["force_rank_from"],
                    row["sufficient_for_unique_completion_in_2d_at_square_rank"],
                )
        self.assertEqual(counts(2, 3)["force_rank_from"], 16)
        self.assertEqual(counts(2, 4)["force_rank_from"], 54)

    def test_fields(self):
        for q in (-1, 0, 1, 6, 12, 15, 20, 45, 2.0, True):
            with self.assertRaises(ValueError):
                counts(q, 3)
        with self.assertRaises(ValueError):
            counts(2, 1)

    def test_omega(self):
        for v in range(256):
            self.assertEqual(v ^ omega(v), omega(omega(v)))
            self.assertEqual(v, shear(shear(v)))

    def test_exterior(self):
        for x, y in combinations(range(64), 2):
            # The sum of the three off-diagonal quadratic evaluations.
            direct = sum(
                (sum((a >> i & 1) * (a >> j & 1) for a in (x, y, x ^ y)) & 1) << k
                for k, (i, j) in enumerate(combinations(range(6), 2))
            )
            self.assertEqual(wedge(x, y, 6), direct)

    def test_rank(self):
        for d in range(1, 7):
            self.assertEqual(Span(field_spread(d), 2 * d).rank, d * d)
        self.assertEqual(rank([]), 0)
        self.assertEqual(rank([5, 2, 7, 1]), 3)

    def test_five_dimensional(self):
        five = [line(*v) for v in [(1, 2), (4, 8), (5, 16), (10, 19), (15, 23)]]
        self.assertEqual(Span(five, 5).rank, 4)
        self.assertEqual(rank(x for t in five for x in t), 5)
        self.assertEqual(Span(five + [line(9, 14)], 5).rank, 5)

    def test_recover(self):
        for d in range(2, 6):
            lines = field_spread(d)
            cutoff = counts(2, d)[
                "sufficient_for_unique_completion_in_2d_at_square_rank"
            ]
            s = Span(lines[:cutoff], 2 * d)
            self.assertEqual(s.complete(), lines[cutoff:])
        self.assertEqual(Span(exceptional(), 6).complete(), ())

    def test_incident(self):
        for source in (exceptional(), field_spread(3), boundary()):
            span = Span(source, 6)
            values = {0}
            for p in span.columns:
                values |= {v ^ p for v in values}
            for x in range(1, 64):
                direct = {y for y in range(64) if wedge(x, y, 6) in values}
                got = {0}
                for v in span.incident(x):
                    got |= {y ^ v for y in got}
                self.assertEqual(got, direct)

    def test_boundary_files(self):
        for n, lines in [(17, boundary()), (18, exceptional()[:-3])]:
            data = json.loads((ROOT / f"examples/repairs-{n}.json").read_text())
            self.assertEqual(tuple(map(tuple, data["triples"])), lines)
            result = recover(data)
            self.assertEqual(result["plucker_rank"], 9)
            self.assertEqual(result["dimension_with_listed_repairs"], 13)
            self.assertEqual(result["unique_line_at_every_point"], n == 18)
            self.assertEqual(result["satisfies_completion_theorem"], n == 18)
        self.assertEqual(result["missing_triples"], exceptional()[-3:])

    def test_reject(self):
        for data in (
            {},
            {"n": 5, "triples": []},
            {"n": 4, "triples": {}},
            {"n": 4, "triples": [[1, 2, 2]]},
            {"n": 4, "triples": [[1, 2, 3], [1, 4, 5]]},
            {"n": 4, "triples": [[2, 8, 16]]},
            {"n": 4, "triples": [[True, 2, 3]]},
        ):
            with self.assertRaises(ValueError):
                recover(data)
        with self.assertRaises(ValueError):
            Span([], 4).incident(0)
        with self.assertRaises(ValueError):
            Span([], 4).complete()

    def test_sections(self):
        field = Span(field_spread(3), 6).sections()
        other = Span(exceptional(), 6).sections()
        self.assertEqual(field, {5: 21, 9: 280, 13: 210})
        self.assertEqual(other, {5: 5, 7: 80, 9: 120, 11: 160, 13: 130, 15: 16})
        self.assertEqual(sum(other.values()), 511)


if __name__ == "__main__":
    unittest.main()
