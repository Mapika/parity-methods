"""Check shortest expressions against breadth-first search, and conditional
probabilities against literal random walks on all syndromes.
"""

from collections import Counter, deque
from fractions import Fraction
from itertools import product
from math import log2
from pathlib import Path
import random
import sys
import unittest

if not __debug__:
    raise RuntimeError("Run the certificate checks without -O or PYTHONOPTIMIZE.")


sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from benchmarks.entropy.incidence import gf4, histogram, quotient  # noqa: E402
from src.entropy.express import affine, encode_symmetric, factor, projective  # noqa: E402
from src.entropy.field import FiniteField  # noqa: E402
from src.entropy.rank_walk import classes, coset_weights, distance, edges, steps  # noqa: E402


def upper(d):
    return [(i, j) for i in range(d) for j in range(i, d)]


def square(d, row):
    out = [[0] * d for _ in range(d)]
    for (i, j), a in zip(upper(d), row, strict=True):
        out[i][j] = out[j][i] = a
    return out


def column(f, x):
    return tuple(f.mul(x[i], x[j]) for i, j in upper(len(x)))


def generators(f, d, binary):
    result = set()
    for x in product(range(f.q), repeat=d):
        u = column(f, x)
        if binary:
            result.add((1, *u))
        elif any(x) and next(t for t in x if t) == 1:
            for c in range(1, f.q):
                result.add(f.scale(c, u))
    return sorted(result)


def bfs(f, columns):
    zero = (0,) * len(columns[0])
    distances = {zero: 0}
    queue = deque([zero])
    while queue:
        v = queue.popleft()
        for u in columns:
            w = f.plus(u, v)
            if w not in distances:
                distances[w] = distances[v] + 1
                queue.append(w)
    return distances


def packed4(d):
    return [
        sum(gf4(x[i], x[j]) << (2 * a) for a, (i, j) in enumerate(upper(d)))
        for x in product(range(4), repeat=d)
    ]


def literal(d, stop):
    """Integer XOR convolution, with no matrix classification."""
    columns = packed4(d)
    n = len(columns)
    now = {0: 1}
    for t in range(stop + 1):
        nxt = Counter()
        for x, mass in now.items():
            for y in columns:
                nxt[x ^ y] += mass
        # The zero point is a fixed shift under this transitive action.
        # Check each shift for small cases and three otherwise.
        take = columns if d < 3 else [columns[i] for i in (0, 17, -1)]
        values = {
            sum(Fraction(c * c, nxt[x ^ y]) for x, c in now.items()) * n / n**t - 1
            for y in take
        }
        assert len(values) == 1
        yield now, values.pop()
        now = nxt


class Tests(unittest.TestCase):
    def test_six_points_modulo_lines(self):
        """Reduce the 5,440 lines of AG(4,4) directly, without moment matrices."""
        lines, rank, cols = quotient()
        self.assertEqual((lines, rank), (5440, 235))
        self.assertEqual(histogram(3, [1, 2, 4]), [1, 3, 3, 1])
        self.assertEqual(list(coset_weights(2, 4)), [1, 256, 16320, 274176, 1029231, 774144, 3024])
        # Every even sum of at most four columns splits into two pair sums.
        pairs = {a ^ b for a in cols for b in cols}
        self.assertEqual(len(pairs), 1 + 16320)
        a, b, c, d = (1 << i for i in (0, 2, 4, 6))
        w = cols[a] ^ cols[b] ^ cols[a ^ b] ^ cols[c] ^ cols[d] ^ cols[c ^ d]
        self.assertTrue(pairs.isdisjoint(w ^ y for y in pairs))

    def test_field(self):
        for q in (2, 3, 4, 5, 7, 8, 9, 16, 25, 27, 32, 49, 64, 81, 125):
            f = FiniteField(q)
            for x in range(q):
                self.assertEqual(f.add(x, f.neg(x)), 0)
                if x:
                    self.assertEqual(f.mul(x, f.inv(x)), 1)
            rng = random.Random(q)
            for _ in range(80):
                x, y, z = (rng.randrange(q) for _ in range(3))
                self.assertEqual(f.mul(x, f.add(y, z)), f.add(f.mul(x, y), f.mul(x, z)))
        f = FiniteField(4)
        self.assertTrue(
            all(f.mul(x, y) == gf4(x, y) for x, y in product(range(4), repeat=2))
        )

    def test_binary_syndromes(self):
        for q, d in ((2, 3), (4, 1), (4, 2), (4, 3), (8, 2), (16, 2)):
            f = FiniteField(q)
            dist = bfs(f, generators(f, d, True))
            self.assertEqual(len(dist), 2 * q ** len(upper(d)))
            self.assertEqual(
                Counter(dist.values()), Counter(dict(enumerate(coset_weights(f.g, d))))
            )
            for (p, *s), t in dist.items():
                m = square(d, s)
                out = affine(f, m, p)
                self.assertEqual(len(set(out)), t)
                self.assertEqual(len(out), t)
                self.assertEqual(t % 2, p)
                self.assertEqual(encode_symmetric(f, d, [(1, v) for v in out]), m)

    def test_projective_syndromes(self):
        for q, d in ((3, 2), (3, 3), (4, 2), (5, 2), (7, 2), (9, 2)):
            f = FiniteField(q)
            dist = bfs(f, generators(f, d, False))
            self.assertEqual(len(dist), q ** len(upper(d)))
            self.assertEqual(max(dist.values()), d + (f.p == 2 and not d % 2))
            for s, t in dist.items():
                m = square(d, s)
                terms = projective(f, m)
                self.assertEqual(len(terms), t)
                self.assertEqual(len({x for _, x in terms}), t)
                self.assertTrue(
                    all(c and next(y for y in x if y) == 1 for c, x in terms)
                )
                self.assertEqual(encode_symmetric(f, d, terms), m)

    def test_mixed_rank(self):
        rng = random.Random(901)
        for q in (2, 3, 4, 5, 8, 9, 25, 27, 64):
            f = FiniteField(q)
            for d in (1, 2, 5, 8, 14):
                for alt in (True, False):
                    a = [0 if alt and i == j else rng.randrange(q) for i, j in upper(d)]
                    M = square(d, a)
                    ts = factor(f, M)
                    self.assertEqual(encode_symmetric(f, d, ts), M)
                    self.assertLessEqual(len(ts), d + (alt and f.p == 2))

    def test_rank_walk(self):
        for d in range(1, 4):
            sizes = classes(2, d)
            walk = steps(2, d, d + 2)
            for (probs, tau), row in zip(literal(d, d + 2), walk, strict=True):
                counts = Counter()
                for state, w in row.paths.items():
                    if w:
                        counts[w] += sizes[state]
                self.assertEqual(Counter(probs.values()), counts)
                self.assertEqual(len(probs), row.support)
                self.assertEqual(tau, row.tau)
                bits = -sum((w / row.mass) * log2(w / row.mass) for w in probs.values())
                self.assertAlmostEqual(bits, row.bits, places=9)

    def test_edge_balance(self):
        for g in (1, 2, 3, 5, 8):
            for d in range(1, 22):
                size = classes(g, d)
                for x in size:
                    a = edges(g, d, x)
                    self.assertEqual(sum(a.values()), 1 << (g * d))
                    for y in a:
                        self.assertEqual(a[y] * size[x], edges(g, d, y)[x] * size[y])
                    for p in (0, 1):
                        self.assertEqual(distance(x, p) % 2, p)

    def test_invalid(self):
        f = FiniteField(4)
        for q in (0, 1, 6, 12, 15, 21, 33):
            with self.assertRaises(ValueError):
                FiniteField(q)
        for M in ([], [[0, 1]], [[0, 1], [0, 0]], [[-1]], [[4]], [[1.0]]):
            with self.assertRaises(ValueError):
                factor(f, M)
        with self.assertRaises(ValueError):
            affine(FiniteField(3), [[1]], 1)
        with self.assertRaises(ValueError):
            projective(FiniteField(2), [[1]])
        with self.assertRaises(ValueError):
            FiniteField(4, 5)
        with self.assertRaises(ValueError):
            edges(2, 4, (1, True))


if __name__ == "__main__":
    unittest.main()
