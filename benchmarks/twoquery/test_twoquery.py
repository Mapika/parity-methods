"""Regression tests for the two-query paper."""

from fractions import Fraction
from itertools import product
from pathlib import Path
import unittest

from src.twoquery import private, trees, walk
from . import replay


class AdaptiveTests(unittest.TestCase):
    def test_all_binary_trees(self):
        self.assertEqual(replay.four_patterns(), (27648, 4608))

    def test_matchings(self):
        self.assertEqual(replay.palette_matchings(), 1152)
        self.assertEqual(len(trees.maximum(((0, 1), (0, 2), (1, 3), (3, 1)))), 2)

    def test_original_second_address(self):
        t = trees.Tree(0, (0, 1, 2), ((1, 2, 0), (0, 2, 1), (2, 0, 1)))
        x = (1, 1, 2)
        self.assertEqual(t.pattern(x, {0}), 3)
        self.assertEqual(t.masked(3, 3).follow(x + (1, 2)), walk.Edge(3, 1, 4, 2, 1))
        self.assertEqual(t.pattern(x, {1}), 1)
        self.assertEqual(t.masked(1, 3).follow(x + (1, 2)).label, 0)
        self.assertRaises(ValueError, list, t.edges(((0, 1, 2),) * 3))

    def test_load_and_unbalanced_palettes(self):
        t = trees.Tree(0, (2, 1, 1), ((0, 0, 0), (0, 1, 0), (0, 1, 1)))
        cards = [[0] * 3 for _ in range(3)]
        for edge in t.edges(((0, 1, 2),) * 3):
            for v, a in edge.vertices:
                cards[v][a] += 1
        self.assertEqual(cards, [[3] * 3, [2] * 3, [1] * 3])
        self.assertEqual(len(list(t.edges(((0, 1), (1,), (0, 2))))), 3)


class DescriptionTests(unittest.TestCase):
    def test_example(self):
        sample = Path(__file__).resolve().parents[2] / "examples/marked-walk.json"
        case, start, a = walk.read_case(sample)
        self.assertEqual(case, walk.square(3))
        b = (1, 1, 0)
        self.assertEqual(case.encode(start, a), (walk.Record(3, 1, 3, (1,)),))
        self.assertEqual(case.encode(start, b), (walk.Record(3, 1, 3, (0,)),))
        self.assertEqual(case.test(1, 3, (0, 0)).marks, (3,))
        self.assertEqual(walk.report(case, start, b)["recovered"], b)
        with self.assertRaises(ValueError):
            case.decode(start, (walk.Record(3, 1, 3, ()),))

    def test_endpoint_incomplete(self):
        data = walk.multiplicity(7)
        self.assertEqual(
            (data["endpoint"], data["with_first"], data["with_marks"]), (32, 16, 1)
        )

    def test_parallel_edges_charge(self):
        e = walk.Edge(0, 0, 1, 1, 0)
        step = walk.Step(0, (e, e, e), ((0, 1),))
        case = walk.Experiment((0, 1), (step, step), 4)
        self.assertEqual(case.trace(0, (1, 0))[1], (Fraction(1, 4), Fraction(1, 4)))
        self.assertFalse(case.test(1, 2, (0, 0)).pools[2])
        self.assertEqual(
            case.encode(0, (1, 0)), (walk.Record(1, 1, 1, ()), walk.Record(2, 0, 1, ()))
        )
        self.assertEqual(case.decode(0, case.encode(0, (1, 0))), (1, 0))

    def test_false_reply_edges_can_mark_a_time(self):
        e = walk.Edge(0, 0, 1, 1, 0)
        phantom = walk.Edge(0, 0, 1, 2, 0)
        a = walk.Step(0, (e, phantom), ((0, 1),))
        b = walk.Step(0, (phantom,), ())
        case = walk.Experiment((0, 1), (a, b), 16)
        self.assertIn((1, 2), case.test(1, 2, (0, 0)).pools[2])
        self.assertEqual(case.test(1, 2, (0, 0)).marks, (2,))
        self.assertEqual(case.decode(0, case.encode(0, (1, 0))), (1, 0))

    def test_absence_then_first_move(self):
        empty = walk.Step(2, (), ())
        case = walk.Experiment((0,) * 4, (empty,) + walk.square(2).steps, 8, 2)
        self.assertEqual(case.encode(0, (0, 1, 1))[0].first, 2)
        self.assertRaises(ValueError, case.trace, 0, (1, 1, 1))
        self.assertEqual(walk.square(0).decode(0, ()), ())
        self.assertRaises(ValueError, case.decode, 0, ())

    def test_illegal_edges(self):
        e = walk.Edge(0, 1, 1, 0, 0)
        for label, match in ((1, ((0, 1),)), (0, ((0, 1), (1, 0)))):
            with self.assertRaises(ValueError):
                walk.Experiment((1, 0), (walk.Step(label, (e,), match),), 2)
        self.assertRaises(
            ValueError, walk.Experiment, (0, 0), (walk.Step(0, (e,), ((0, 1),)),), 4
        )

    def test_mixed(self):
        total, tests, many = replay.mixed_trials(12)
        self.assertEqual(tests, 288)
        self.assertTrue(total > many > 0)

    def test_uniformity_and_fair_cost(self):
        # Fair coins at unmatched positions lead to the same legal stay string.
        s = walk.Step(0, (walk.Edge(0, 0, 1, 0, 0),), ((0, 1),))
        t = walk.Step(1, (walk.Edge(1, 0, 2, 0, 1),), ((1, 2),))
        case = walk.Experiment((0, 0, 0), (s, t, t, s), 10, 3)
        arrives = [Fraction(0)] * 3
        moves = visits = Fraction(0)
        for start in range(3):
            for bits in product(range(2), repeat=4):
                try:
                    path, _ = case.trace(start, bits)
                except ValueError:
                    continue
                count = sum(v in step.partners() for v, step in zip(path, case.steps))
                prob = Fraction(1, 3 * 2**count)
                arrives[path[-1]] += prob
                moves += sum(bits) * prob
                visits += count * prob
        self.assertEqual(arrives, [Fraction(1, 3)] * 3)
        self.assertEqual(moves, Fraction(4, 3))
        self.assertEqual(visits, 2 * moves)


class ExactTests(unittest.TestCase):
    def test_density(self):
        self.assertEqual(sum(replay.density_check(m) for m in range(1, 7)), 16527)

    def test_queries(self):
        self.assertGreater(replay.pir_answers(6), 10000)
        for k in range(2, 90):
            c = private.costs(k)
            self.assertGreaterEqual(c["width_bits"], c["fixed_width_lower_bound_bits"])
            self.assertGreaterEqual(c["entropy_bits"], c["entropy_lower_bound_bits"])
        self.assertEqual(private.costs(2)["entropy_bits"], 0)
        self.assertRaises(ValueError, private.pair, 2, 1, 2)
        self.assertRaises(ValueError, private.partner, 1, 1)

    def test_suffix(self):
        count, collisions = replay.suffix_check(5, 113)
        self.assertEqual(count, 2880)
        self.assertGreater(collisions, 0)


if __name__ == "__main__":
    unittest.main()
