"""Tests of pruning, residual predictions and matrix test identities."""

import json
from fractions import Fraction as Q
from pathlib import Path
import unittest

from src.testing.decoder import (
    check_row,
    evaluate,
    expand,
    iterate,
    parse_row,
    run,
    verify,
)
from benchmarks.testing.cases import endpoint, multiplexer, nonlinear
from benchmarks.testing.matrices import check_matrices


class TestDecoder(unittest.TestCase):
    def test_exact_endpoint(self):
        data = endpoint()
        self.assertEqual(
            data, json.loads(Path("examples/three-query.json").read_text())
        )
        words = data["words"]
        rows = [check_row(i, row, words, "1/6") for i, row in enumerate(data["rows"])]
        for word in words:
            q = Q(0)
            for estimate in iterate(word, rows, Q(1, 2), 8):
                self.assertEqual(
                    tuple(x * y for x, y in zip(word, estimate)),
                    (1 - q,) * 3 + (1 + q,) * 3,
                )
                q = (Q(1, 4) + q**3) / Q(3, 4)

    def test_rare_branch(self):
        data = nonlinear()
        words = data["words"]
        for i in range(0, len(words[0]), 128):
            row = check_row(i, data["rows"][i], words, data["delta"])
            self.assertEqual(row.uniform_abort, Q(1, 2))
            self.assertEqual(row.clean_abort, Q(1, 128))
            self.assertEqual(row.load, Q(1, 64))
            self.assertEqual(row.mass, 0)
            self.assertEqual(len(row.marks), 1)
        self.assertEqual(check_row(0, data["rows"][0], words, "1/6").error, Q(1, 128))

    def test_multiplexer(self):
        data = multiplexer()
        row = check_row(5, data["rows"][5], data["words"], data["delta"])
        self.assertEqual(row.top, {(0, 1, 2): Q(1, 2), (0, 3, 4): Q(-1, 2)})
        self.assertEqual(row.mass, 1)
        self.assertEqual(row.mean[(1, 2)], Q(1, 2))
        self.assertEqual(row.error, 0)
        self.assertEqual(verify(data, 4)["words"], 32)

    def test_repeated_address(self):
        row = parse_row([[1, [0, [0, -1, 1], [0, -1, 1]]]], 1)
        self.assertEqual(row[0][1], (0, -1, 1))
        self.assertEqual(run(row[0][1], (1,)), (1, (0,)))
        self.assertEqual(expand(row, Q(1))[1], {(0,): Q(1)})
        self.assertEqual(evaluate({(): Q(2, 5)}, (1,)), Q(2, 5))

    def test_fractional_weights(self):
        row = [["7/8", [0, -1, 1]], ["1/8", [0, 1, -1]]]
        checked = check_row(0, row, [(1,), (-1,)], 1, "1/4")
        self.assertEqual(checked.error, Q(1, 8))
        self.assertEqual(checked.mean, {(0,): Q(3, 4)})
        values = list(iterate((1,), [checked], Q(1, 4), 3))
        self.assertEqual(values[1], (Q(12, 13),))

    def test_reject_invalid_tree(self):
        for tree in [2, True, [1, 1], [-1, -1, 1], [0, 1, [0, 1, [0, -1, [0, 1, 1]]]]]:
            with self.assertRaises(ValueError):
                parse_row([[1, tree]], 1)
        for p in [0, -1, "4/5", 1.0, False]:
            with self.assertRaises(ValueError):
                parse_row([[p, 1]], 1)

    def test_reject_invalid_code(self):
        for key, bad in [
            ("words", [[1] * 6] * 2),
            ("words", [[1, -1]]),
            ("words", [[0] * 6]),
            ("rows", []),
            ("delta", "1/4"),
            ("radius", "1/4"),
            ("radius", "2/3"),
        ]:
            with self.assertRaises(ValueError):
                verify({**endpoint(), key: bad}, 3)

    def test_matrix_checks(self):
        checks = check_matrices(4)
        self.assertGreater(checks["slot_instances"], 0)
        self.assertGreater(checks["split_instances"], 0)


if __name__ == "__main__":
    unittest.main()
