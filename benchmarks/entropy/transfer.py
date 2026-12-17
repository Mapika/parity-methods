"""Audit the signed posterior identities with rational arithmetic.

No matrix or rank model is used here. Every conditional probability is
computed from enumerated integer walk counts. Trouble with centering may
not be visible on a binary field, so the odd cases require a nonzero error.
"""

from collections import Counter
from fractions import Fraction as F
from itertools import permutations, product
from math import comb


if not __debug__:
    raise RuntimeError("Run the certificate checks without -O or PYTHONOPTIMIZE.")


def step(counts, labels, prime):
    nxt = Counter()
    for x, m in counts.items():
        for v in labels:
            nxt[(x + v) % prime] += m
    return nxt


def centered(counts, nxt, labels, p):
    n = len(labels)
    return {
        s: [F(n * counts[(s - v) % p], total) - 1 for v in labels]
        for s, total in nxt.items()
    }


def second(values, weights):
    return sum(weights[s] * values[s] ** 2 for s in weights) / sum(weights.values())


def mean_sq(rows, weights):
    return [
        second({s: rows[s][i] for s in weights}, weights)
        for i in range(len(next(iter(rows.values()))))
    ]


def cases():
    # The binary example is audited in F2 with repeated labels. In odd
    # characteristic each target gets two overlapping fractional triples.
    yield 2, (0, 0, 1, 1, 1), [0, 1, 2, 3, 4]
    for p in (3, 5, 7, 11, 17):
        labels = (0, *range(p), 1, p - 1, 0)
        neg = [0, *(1 + (-j) % p for j in range(p)), p + 2, p + 1, p + 3]
        yield p, labels, neg


def triples(v, p, x):
    # Ordered triples (x,0,0) and (x,1,-1) share the same first label.
    # Permutations are added with multiplicity even for repeated entries.
    plus = v.index(1)
    minus = v.index(p - 1, plus + 1) if p == 2 else v.index(p - 1)
    T = Counter()
    for r, weight in (((x, 0, 0), F(1, 8)), ((x, plus, minus), F(1, 10))):
        for a, b, c in permutations(r):
            assert (v[a] + v[b] + v[c] - v[x]) % p == 0
            T[a, b, c] += weight
    return T


def kernel(v, p, neg, x):
    # Build probabilities through the input experiment. Compare with the
    # claimed row formula, including coincident outputs.
    n = len(v)
    indices = range(n)
    T = triples(v, p, x)
    ell = [F(0)] * n
    for (a, b, c), weight in T.items():
        ell[a] += weight
    assert 0 < sum(ell) and max(ell) <= 1
    K = [Counter() for _ in indices]
    for a in indices:
        K[a][x] += 1 - ell[neg[a]] / 2
        for (u, b, c), weight in T.items():
            if u == neg[a]:
                assert (v[x] + v[a] - v[b] - v[c]) % p == 0
                K[b][c] += weight / 2
    for b in indices:
        assert sum(K[b].values()) == 1 + (ell[b] - ell[neg[b]]) / 2
        for c in indices:
            assert K[b][c] == (
                (1 - ell[neg[b]] / 2) * (x == c)
                + sum((T[b, c, d] for d in indices), F(0)) / 2
            )
    return K, sum(ell) / n


def test(p, v, neg, rounds):
    N = len(v)
    indices = range(N)
    assert all(v[neg[a]] == (-v[a]) % p and neg[neg[a]] == a for a in indices)
    kernels = [kernel(v, p, neg, x) for x in indices]
    alpha = min(rho for _, rho in kernels)
    pre = Counter({0: 1})
    now = step(pre, v, p)
    f = centered(pre, now, v, p)
    n_rows = n_err = 0

    for r in range(rounds):
        nxt = step(now, v, p)
        g = centered(now, nxt, v, p)
        U = max(mean_sq(f, now))
        assert U <= F(N - 1, r + 1)
        assert max(mean_sq(g, nxt)) <= (1 - alpha / 4) * U + F(7, r + 1)
        for x, (K, rho) in enumerate(kernels):
            main, err = {}, {}
            for s in nxt:
                main[s] = sum(
                    F(now[(s - v[b]) % p], nxt[s])
                    * sum(w * f[(s - v[b]) % p][c] for c, w in K[b].items())
                    for b in indices
                    if now[(s - v[b]) % p]
                )
                err[s] = sum((sum(K[b].values()) - 1) * g[s][b] for b in indices) / N
                assert main[s] + err[s] == g[s][x]
                n_rows += 1
                n_err += int(bool(err[s]))
            assert second(main, nxt) <= (1 - 3 * rho / 8) * U + F(2, r + 1)
            assert second(err, nxt) <= rho / (2 * (r + 2))
        f, now = g, nxt
    assert (n_err > 0) == (p != 2)
    return n_rows, n_err


def cube(p, d):
    # Exhaust the hidden bits and all attainable observations for uniform noise
    # in the radius-one Hamming ball on a shortest expression consisting of the unit vectors.
    A = set(product(range(p), repeat=d))
    support = [v for v in A if sum(x != 0 for x in v) <= 1]

    def add(x, y):
        return tuple((a + b) % p for a, b in zip(x, y))

    neighbors = set(add(w, (1,) + (0,) * (d - 1)) for w in support)
    tv = 1 - F(len(set(support) & neighbors), len(support))
    words = list(product((0, 1), repeat=d))
    compatible = {}
    for z in words:
        for w in support:
            compatible.setdefault(add(z, w), z)
    errors = Counter()
    for z in words:
        for w in support:
            target = compatible[add(z, w)]
            errors[sum(a != b for a, b in zip(z, target))] += 1
    assert max(errors) <= (2 if p == 2 else 4)
    assert sum(n * m for n, m in errors.items()) >= F(d, 2) * (1 - tv) * sum(
        errors.values()
    )
    assert len(support) == sum(comb(d, i) * (p - 1) ** i for i in range(2))
    return sum(errors.values())


if __name__ == "__main__":
    total = nonzero = 0
    for args in cases():
        checked, err = test(*args, rounds=10)
        total += checked
        nonzero += err
    print(
        f"{total} posterior identities including {nonzero} nonzero centering corrections"
    )
    trials = sum(cube(p, d) for p, d in ((2, 8), (3, 6), (5, 5)))
    print(f"{trials} cube and noise pairs verified")
