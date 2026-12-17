"""Exact short examples for odd-query repair and the finite constants."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import comb

from src.odd.bounds import Parameters, Witness, replay, search


def evaluate_grid():
    for q, r, n in [
        (2, 3, 10**6),
        (2, 5, 10**6),
        (2, 7, 10**6),
        (3, 5, 10**9),
        (2, 3, 10**10),
        (2, 5, 10**10),
        (2, 7, 10**10),
    ]:
        p = Parameters(n, q, r, n // 10)
        data = search(p)
        for key, witness in data["witness"].items():
            if witness is None:
                assert data["upper"][key] == p.cap
                continue
            check = replay(p, Witness(**witness))
            assert getattr(check, key) == data["upper"][key]
        yield data


def product_weight(W, a, D):
    out = F(1)
    for pool, x in zip(W, a, strict=True):
        out *= F(D * pool.count(x), len(pool))
    return out


def pool_check(D, h, length):
    """Enumerate all pools, including all prescribed tuples with repeats."""
    pools = list(product(range(D), repeat=length))
    words = list(product(pools, repeat=h))
    A = list(product(range(D), repeat=h))
    weights = {a: [product_weight(w, a, D) for w in words] for a in A}
    for a in A:
        assert sum(weights[a]) == len(words)
        for b in A:
            actual = sum(
                (x - 1) * (y - 1) for x, y in zip(weights[a], weights[b], strict=True)
            )
            target = F(1)
            for x, y in zip(a, b, strict=True):
                target *= 1 + F(D * (x == y) - 1, length)
            assert actual == (target - 1) * len(words)
    return len(A) ** 2 * len(words)


def response_correct(x, y, z, modulus):
    w = tuple(c - (c > b) for b, c in zip(x, z, strict=True))
    assert (
        tuple(
            a - (modulus - 1) * b + modulus * c for a, b, c in zip(y, z, w, strict=True)
        )
        == x
    )
    return w


def grid_check(d):
    """Stade's grid, after excluding one preimage in each coordinate."""
    modulus = 5 * d
    size = (modulus - 1) ** d
    total = 0
    for x in product(range(modulus), repeat=d):
        images = [set(), set(), set()]
        for z in product(
            *[[c for c in range(modulus) if c != (b + 1) % modulus] for b in x]
        ):
            y = tuple((a - b) % modulus for a, b in zip(x, z, strict=True))
            w = response_correct(x, y, z, modulus)
            for image, leg in zip(images, (y, z, w), strict=True):
                image.add(leg)
            total += 1
        assert all(len(i) == size for i in images)
        assert 4 * modulus**d <= 5 * size
    return total


def hypergeom_check(n, r, a):
    """Full pattern probabilities in each of two urns and the Bayes error."""
    laws = []
    for b in [a, n - a]:
        census = Counter(
            tuple(int(i in u) for i in range(r)) for u in combinations(range(n), b)
        )
        laws.append(census)
    return F(sum(min(laws[0][u], laws[1][u]) for u in laws[0]), 2 * comb(n, a))


def tree_checks(q=3):
    """A ternary adaptive tree; e is a signed error, not a probability."""
    labels = range(q)

    def visit(row, level, prefix):
        if level == len(row):
            y = (prefix[0] + 2 * prefix[-1] + prefix[1]) % q
            return [F(y == i) for i in labels]
        address = sum(prefix, 1) % q
        result = [F(0)] * q
        for a in labels:
            v = visit(row, level + 1, prefix + (a,))
            for i in labels:
                result[i] += row[level][address][a] * v[i]
        return result

    total = 0
    for z in product(labels, repeat=q):
        word = [[F(a == c) for a in labels] for c in z]
        e = [[F((a == c) - (a == (c + 1) % q), 4) for a in labels] for c in z]
        v = [
            [x - y for x, y in zip(i, j, strict=True)]
            for i, j in zip(word, e, strict=True)
        ]
        for r in (3, 5):
            out = visit([e] * r, 0, ())
            assert sum(map(abs, out)) <= F(1, 2) ** r
            direct = visit([word] * r, 0, ())
            terms = [
                visit([e] * j + [v] + [word] * (r - j - 1), 0, ()) for j in range(r)
            ]
            assert all(direct[a] - out[a] == sum(t[a] for t in terms) for a in labels)
            total += q**r * (2 + r)
    return total


def accepted_seeds():
    """Disjoint row alternatives with unequal marginal weights, h=2."""
    D = 3
    length = 4
    seeds = {(0, 0): F(1, 2), (0, 1): F(1, 3), (2, 2): F(1, 6)}
    blocks = list(product(product(range(D), repeat=length), repeat=2))
    masses = [[product_weight(W, a, D) for a in seeds] for W in blocks]
    raw = [
        sum(p * x for p, x in zip(seeds.values(), row, strict=True)) for row in masses
    ]
    # The finite example checks the calibration itself, not just its variance bound.
    acceptance = [
        sum(row[i] for row, x in zip(masses, raw, strict=True) if x <= 4) / len(blocks)
        for i in range(len(seeds))
    ]
    assert min(acceptance) >= F(1, 2) and len(set(acceptance)) > 1
    assert min(raw) == 0 and max(raw) > 4
    retained = [F(0)] * len(seeds)
    for row, x in zip(masses, raw, strict=True):
        if x > 4:
            continue
        density = [
            w * p / (8 * a)
            for w, p, a in zip(row, seeds.values(), acceptance, strict=True)
        ]
        assert sum(density) <= 1
        for i, k in enumerate(density):
            retained[i] += k / len(blocks)
    assert retained == [p / 8 for p in seeds.values()]
    return len(blocks), acceptance


def score_checks():
    """Compare measured shift divergence and entropy increments with each estimate.

    Repetition over prime fields has many disjoint single-symbol identities.
    Use small parameters to keep the exhaustive sums exact.
    """
    from src.odd.bounds import variance

    checks = 0
    for q, r in product((2, 3, 5), (3, 5, 7)):
        n = 8
        params = Parameters(n, q, r, 3)
        atoms = [F(n, params.D)] * q
        atoms[0] = F(r * params.m, params.D)
        p = [F(i == 0) for i in range(q)]
        times = []
        for t in range(24):
            new = [
                sum(p[(x - a) % q] * mass for a, mass in enumerate(atoms))
                for x in range(q)
            ]
            div = [
                sum((p[(x - a) % q] - new[x]) ** 2 / new[x] for x in range(q))
                for a in range(q)
            ]
            u = max(div)
            assert u <= F(params.D - 1, t + 1)
            assert div[0] <= (params.B - 1) / (t + 1)
            assert not times or u <= times[-1]
            times.append(u)
            p = new
        for ell in range(params.h, 16):
            V = variance(params, ell)
            for t, u in enumerate(times[:-ell]):
                gain = min(4 * u, 2 + 2 * u) if q == 2 else 2 + 2 * u
                assert times[t + ell] <= (params.B - 1) / (t + 1) + V * gain
                checks += 1
    return checks
