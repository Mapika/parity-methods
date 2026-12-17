"""Independent finite checks of the encoding, local budget and suffix bounds."""

from __future__ import annotations

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product
from random import Random

from src.twoquery.private import answer, decode, pair, partner, side
from src.twoquery.trees import Tree, all_versions, online, realized
from src.twoquery.walk import Edge, Experiment, Step, multiplicity


def four_patterns():
    """Exhaust all adaptive binary trees on three addresses and all overwrite sets."""
    checks, repeats = 0, 0
    palettes = ((0, 1),) * 11
    for v, children, table in product(
        range(3), product(range(3), repeat=2), product(range(2), repeat=4)
    ):
        tree = Tree(v, children, (table[:2], table[2:]))
        versions = all_versions((tree,), 3)
        degrees = Counter()
        for version in versions:
            for e in version.edges(palettes):
                assert e.v != e.w
                degrees.update(e.vertices)
        assert sum(degrees[i, 0] for i in range(11)) == 16
        assert all(degrees[i, 0] == degrees[i, 1] for i in range(11))
        for x in product(range(2), repeat=3):
            for mask in range(8):
                forbidden = {i for i in range(3) if mask >> i & 1}
                y = tuple(0 if i in forbidden else u for i, u in enumerate(x))
                e = tree.follow(y)
                version = versions[tree.pattern(x, forbidden)]
                read = version.follow(x + (1,) * 8)
                assert read.label == e.label
                assert not forbidden & {read.v, read.w}
                repeats += e.v == e.w and e.v in forbidden
                checks += 1
    return checks, repeats


def palette_matchings():
    """Compare the online construction with exhaustive matching on actual answers."""
    tables = (
        Tree(0, (0, 1), ((1, 1), (1, 0))),
        Tree(1, (2, 1), ((1, 0), (0, 1))),
        Tree(2, (0, 2), ((0, 0), (1, 1))),
    )
    count = 0
    for trees in product(tables, repeat=2):
        versions = all_versions(trees, 3)
        for x, target in product(product(range(2), repeat=3), range(2)):
            matched = online(trees, x, target)
            for deleted in range(8):
                palettes = tuple(
                    (1 - u,) if deleted >> i & 1 else (0, 1) for i, u in enumerate(x)
                )
                after = realized(versions, x, target, palettes)
                assert len(after) >= len(matched) - deleted.bit_count()
                assert len({v for pair in after for v in pair}) == 2 * len(after)
                count += 1
    return count


def random_case(rng, length):
    """Sparse realized matchings mixed with parallel, unused and hypothetical edges."""
    answers = tuple(rng.randrange(3) for _ in range(4))
    steps = []
    for _ in range(length):
        label = rng.randrange(3)
        vertices = rng.sample(range(4), 4)
        pairs = tuple(zip(vertices[::2], vertices[1::2]))[: rng.choice([0, 1, 1, 2, 2])]
        edges = [Edge(i, answers[i], j, answers[j], label) for i, j in pairs]
        for _ in range(rng.randrange(2, 7)):
            i, j = rng.sample(range(4), 2)
            edges.append(
                Edge(i, rng.randrange(3), j, rng.randrange(3), rng.randrange(3))
            )
        if rng.randrange(2):
            edges.append(edges[0])
        steps.append(Step(label, tuple(edges), pairs))
    return Experiment(
        answers, tuple(steps), rng.choice([2, 4, 8, 16, 64, 256]), rng.choice([1, 2, 5])
    )


def brute(case, first, stop, start):
    """Track every hypothetical path separately, without probability merging."""
    paths = [(start, Fraction(1))]
    times = []
    for t in range(first, stop + 1):
        pool = {v for v, p in paths}
        step = case.steps[t - 1]
        edges = [e.vertices for e in step.edges if e.label == step.label]
        if any(v in pool and w in pool for v, w in edges):
            times.append(t)
        assert sum(p for _, p in paths) <= 1
        assert len(pool) < case.limit
        assert pool == case.test(first, t, start).pools[t]
        new = []
        for v, p in paths:
            targets = [a if b == v else b for a, b in edges if v in (a, b)]
            unit = p / (len(targets) + case.weight)
            new.append((v, case.weight * unit))
            new.extend((w, unit) for w in targets)
        paths = [(w, p) for w, p in new if p * case.limit > 1]
    return tuple(times)


def mixed_trials(count=48):
    rng = Random(778)
    total = tests = many = 0
    for _ in range(count):
        case = random_case(rng, 6)
        for v in range(4):
            start = case.vertex(v)
            for f in range(1, 7):
                assert brute(case, f, 6, start) == case.test(f, 6, start).marks
                tests += 1
            codes = []
            for bits in product(range(2), repeat=6):
                u = v
                for bit, step in zip(bits, case.steps):
                    if bit and u not in step.partners():
                        break
                    if bit:
                        u = step.partners()[u]
                else:
                    code = case.encode(v, bits)
                    assert case.decode(v, code) == bits
                    assert code[-1].end == u
                    many += len(code) > 1
                    codes.append(code)
                    total += 1
            assert len(codes) == len(set(codes))
            assert all(
                b[: len(a)] != a for a in codes for b in codes if len(a) < len(b)
            )
    return total, tests, many


def density_check(m):
    """Midpoint cells. Initial heights are in halves, outputs in quarters."""

    def options(d):
        for tail in product(range(3), repeat=m - d):
            if sum(2 - u for u in tail) <= d:
                yield (0,) * d + tail

    feasible = [list(options(d)) for d in range(m + 1)]
    count = 0
    for dv in range(m + 1):
        for dw in range(m - dv + 1):
            s = dv + dw
            for ev, ew in product(range(m + 1 - s), repeat=2):
                new = (s + ev, s + ew)
                for f, g in product(feasible[dv], feasible[dw]):
                    out = [[0] * m, [0] * m]
                    fair = 0
                    for a, heights, cost, top in [(0, f, ev, ew), (1, g, ew, ev)]:
                        for cell, height in enumerate(heights):
                            # Tails stays. Heads stays, moves or freezes, in that order.
                            if cell >= new[a]:
                                out[a][cell] += height
                            if cell >= m - top:
                                if cell >= new[a]:
                                    out[a][cell] += height
                            elif cell >= new[1 - a]:
                                fair += height
                                if cell - cost >= new[1 - a]:
                                    out[1 - a][cell - cost] += height
                    for v, d in enumerate(new):
                        assert not any(out[v][:d])
                        assert max(out[v]) <= 4
                        assert sum(4 - u for u in out[v][d:]) <= 2 * d
                    assert fair >= 4 * m - 5 * (s + ev + ew)
                    count += 1
    return count


def pir_answers(max_k):
    count = 0
    for k in range(2, max_k + 1):
        for i in range(k):
            all_pairs = [pair(k, i, j) for j in range(1, 1 << (k - 1))]
            for s in range(2):
                assert sorted(e[s] for e in all_pairs) == [
                    a for a in range(2, 1 << k) if side(a) == s
                ]
            for queries in all_pairs:
                for x in range(1 << k):
                    replies = tuple(answer(x, q) for q in queries)
                    assert decode(i, queries, replies) == (x >> i) & 1
                    count += 1
    return count


def suffix_check(k, seed):
    """A fixed partner tape on queries with aliases of weights 3, 2 and 1."""
    rng = Random(seed)
    vertices = list(product(range(2, 1 << k), range(3)))
    copies = (0, 0, 0, 1, 1, 2)
    tape = {
        ((u, a), j): (partner(u, j), rng.choice(copies))
        for u, a in vertices
        for j in range(k)
    }
    totals = [[0] * k for _ in range(2)]
    trials = collisions = 0
    for start in vertices:
        buckets = defaultdict(list)
        for mask in range(1 << k):
            u = start
            prices = [0] * k
            for j in reversed(range(k)):
                if mask >> j & 1:
                    v = tape[u, j]
                    # A parity is determined when its last active input is revealed.
                    prices[j] = int(u[0].bit_length() == j + 1) + int(
                        v[0].bit_length() == j + 1
                    )
                    u = v
            b = side(u[0])
            assert b == side(start[0]) ^ side(mask)
            length = 0
            for j, price in enumerate(prices):
                length += price
                totals[b][j] += (3 - start[1]) * length
                buckets[(j, mask >> (j + 1), u)].append(length)
            trials += 1
        for lengths in buckets.values():
            if len(lengths) > 1:
                assert sum(sorted(lengths)[:2]) >= 2
                assert sum(lengths) >= len(lengths)
                collisions += 1
    for row in totals:
        for j, total in enumerate(row):
            # Two sides with three aliases (total weight six) and a fair final side.
            assert total == 3 * (1 << k) * ((1 << (j + 1)) - 2)
    return trials, collisions


def main():
    if not __debug__:
        raise RuntimeError("run replay with Python assertions enabled")
    print("tree runs and repeated overwritten reads", four_patterns())
    print("palette matching comparisons", palette_matchings())
    for i in range(1, 11):
        print(multiplicity(i))
    print("walks, pool comparisons and multisegment walks", mixed_trials(128))
    print("budget density transitions", sum(density_check(m) for m in range(1, 7)))
    print("PIR answers", pir_answers(8))
    trials = [suffix_check(k, j) for k in range(2, 9) for j in range(3)]
    print("PIR walks and nonsingleton suffix classes", tuple(map(sum, zip(*trials))))


if __name__ == "__main__":
    main()
