"""Finite witnesses for Local correction at every query count.

All comparisons and expectations are over integers or exact fractions.
"""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, isqrt, prod

from src.uniform.bounds import exponent, radius


def crossings():
    for r, kind in [
        (3, "adaptive"),
        (3, "signed"),
        (4, "even"),
        (5, "adaptive"),
        (5, "signed"),
        (6, "even"),
    ]:
        lo, hi = radius(r, product=kind == "signed")
        assert hi - lo == F(1, 10**10)
        # Compare in the original root equation. Enclose each positive
        # root by bisection and require a decision over the entire interval.
        for delta, passed in ((lo, False), (hi, True)):
            lam = (1 - 2 * delta) ** r
            eta = F(1, 3)
            if kind == "even":
                assert (eta > lam - (2 * delta) ** r) == passed
                continue
            d = (1 + eta) / (1 + lam)
            a, b = F(0), F(1)
            for _ in range(70):
                y = (a + b) / 2
                if kind == "adaptive":
                    sign = r * y ** (r - 1) - d
                else:
                    sign = r * y ** (r - 1) + (r - 1) * y**r - 1
                if sign < 0:
                    a = y
                else:
                    b = y
            if kind == "adaptive":
                left = (1 - eta / lam) / (1 + lam)
                low, high = [(1 - F(1, r)) * y * d - left for y in (a, b)]
            else:
                # Interval enclosure of (y-y^r)/(1+y) at the maximizer.
                low = eta - lam * (1 - 2 * (a - b**r) / (1 + b))
                high = eta - lam * (1 - 2 * (b - a**r) / (1 + a))
            assert 0 < low <= high if passed else low <= high < 0
        yield [r, kind, int(lo * 10**10), int(hi * 10**10)]


def costs(limit):
    """Check all subset sizes and assignments of roles to each side."""
    checks = Counter()
    for m in range(2, limit + 1):
        r, q = 2 * m, 2 * m - 1
        for bounded in (True, False):
            p = 1 - exponent(r, bounded)
            gamma = m * p - 1
            g = 0 if bounded else gamma
            assert (m - 1) * p < 1 < m * p and q * p < 2
            assert q * p * m - (m - 1) * (2 - p) + g == 2
            if not bounded:
                assert p - F(2, r) == F(4, r * (r + 2) * (r - 1))
            cost = {width: 2 - (m - width + 1) * p for width in range(2, m + 1)}
            for width, d in cost.items():
                assert (m - width) * p + d - (1 - p) == 1
                assert d - (1 - p) == width * p - gamma
            # A common address, two sets of raw inputs, optional partner head.
            for heads in (0, 1):
                for o, v, j in product(
                    range(m), range(m + 1 - heads), range(heads + 1)
                ):
                    size = o + v + j
                    if size == 0:
                        continue
                    if j:
                        supplied = 2 if o + v else 1
                    elif not v:
                        supplied = 1
                    elif not o:
                        supplied = 1 if v == 1 else cost[v]
                    else:
                        supplied = q * p if v == m else cost[v + 1]
                    assert supplied >= size * p, (m, bounded, o, v, j)
                    checks["joined"] += 1
            if bounded:
                continue
            # Counts in (O, L, G prefix, G head) on side A or E in section 12.
            for heads in (0, 1):
                for o, extra, v, j in product(
                    range(m),
                    range(m + 1 - heads),
                    range(m + 1 - heads),
                    range(heads + 1),
                ):
                    size = o + extra + v + j
                    if size == 0:
                        continue
                    if o and extra:
                        supplied = 3 if v else 2
                    elif o:
                        supplied = 2 if v else 1 + j * gamma
                    elif extra and (v or j):
                        supplied = 1 + (cost[m] if v == m else 1)
                    elif extra:
                        supplied = cost[m] if extra == m else 1
                    elif j and v:
                        supplied = 2
                    else:
                        supplied = cost[m] if v == m else 1
                    assert supplied >= size * p, (m, o, extra, v, j)
                    checks["substitution"] += 1
    return dict(checks)


def sparse_translates():
    """The grouped rows excluded by rule 3(b) can violate its raw-slot bound."""
    last_ratio = 0
    for prime in (8191, 131071, 524287, 2147483647):
        assert all(prime % v for v in range(2, isqrt(prime) + 1))
        n = 2 * prime
        # Largest s with (10s)^9 <= P^8.
        s = 0
        for j in reversed(range(prime.bit_length())):
            t = s + 2**j
            if (10 * t) ** 9 <= prime**8:
                s = t
        assert (10 * s) ** 9 <= prime**8 < (10 * (s + 1)) ** 9
        # A pair of progression entries determines u,v. Each address row
        # has eight distinct prefix types before evaluating indicators.
        assert (2 * s) ** 9 < n**8
        assert F(8, 4 * prime * s) ** 9 < F(1, n**13)
        assert F(3 * 8, 4 * prime) ** 9 > F(1, n**13)
        ratio_to_ninth = F(n**10, prime**9)
        assert ratio_to_ninth == 1024 * prime > last_ratio
        last_ratio = ratio_to_ninth
        yield [prime, s, int(ratio_to_ninth)]


def tree(z, reverse=(), padded=False):
    """Three fresh adaptive reads. The short branch ignores two padded reads."""
    answers = []
    for i in range(3):
        if i == 0:
            addr = 0
        elif i == 1:
            addr = 1 + (answers[0] < 0)
        else:
            addr = 3 + 2 * (answers[0] < 0) + (answers[1] < 0)
        v = z[addr]
        if i in reverse:
            v = -v
        answers.append(v)
    a, b, c = answers
    if padded and a < 0:
        return -1
    return a * b * c if (a, b) != (1, -1) else a


def flip_check():
    """Enumerate all words on the seven used bits and all 3 of 12 flip sets."""
    sign = (-1, 1)
    n, f = 12, 3
    patterns = [s for k in range(4) for s in combinations(range(3), k)]
    law = {s: comb(n - 3, f - len(s)) for s in patterns}
    total = sum(law.values())
    lam = F(sum((-1) ** len(s) * h for s, h in law.items()), total)
    assert total == comb(n, f) and 0 < lam < 1
    alpha = (1 - lam) / (2 * lam)
    records = 0
    for padded in (False, True):
        # Unnormalised degree-three Fourier coefficients.
        top = {s: Counter() for s in patterns}
        for z in product(sign, repeat=7):
            count = Counter()
            observed = 0
            for mask in combinations(range(n), f):
                # Apply the corruption before making any query.
                w = tuple(-x if i in mask else x for i, x in enumerate(z))
                a = w[0]
                b = w[1 + (a < 0)]
                path = (0, 1 + (a < 0), 3 + 2 * (a < 0) + (b < 0))
                s = tuple(i for i, j in enumerate(path) if j in mask)
                observed += tree(w, padded=padded)
                count[s] += 1
                records += 1
            assert count == law
            vals = {s: (-1) ** len(s) * tree(z, s, padded) for s in patterns}
            for triple in combinations(range(7), 3):
                w = prod(z[j] for j in triple)
                for s in patterns:
                    top[s][triple] += vals[s] * w
            cond = []
            for parity in (0, 1):
                events = [s for s in patterns if len(s) % 2 == parity]
                cond.append(
                    F(
                        sum(law[s] * vals[s] for s in events),
                        sum(law[s] for s in events),
                    )
                )
            a, b = cond
            assert F(observed, total) == lam * (a + alpha * (a - b))
        assert all(top[s] == top[()] for s in patterns)
        assert sum(abs(v) for v in top[()].values()) == (32 if padded else 96)
    return records


def letter_check():
    """Uniform different-letter changes in a ternary depth-four decoder."""
    n, r, f = 9, 4, 2
    terms = [comb(r, j) * comb(n - r, f - j) * F(-1, 2) ** j for j in range(f + 1)]
    lam = sum(terms) / comb(n, f)
    letters = range(3)
    patterns = list(product(letters, repeat=r))
    out = {}
    checks = 0
    for z in patterns:
        count = Counter()
        for mask in combinations(range(n), f):
            for steps in product((1, 2), repeat=f):
                w = list(z)
                for j, k in zip(mask, steps):
                    if j < r:
                        w[j] = (w[j] + k) % 3
                count[sum(w) % 3] += 1
                checks += 1
        for b in letters:
            out[z, b] = F(count[b], comb(n, f) * 2**f) - lam * int(sum(z) % 3 == b)
    # Contrasts against symbol zero span the top interaction.
    for a in product((1, 2), repeat=r):
        for b in letters:
            assert (
                sum(
                    out[z, b] * (-1) ** z.count(0)
                    for z in product(*[(0, j) for j in a])
                )
                == 0
            )
    for order in range(3, 10):
        for r in range(4, 16, 2):
            for j in range(1, 40):
                delta = F(j, 160)
                target = (1 + (1 - 2 * delta) ** r - (2 * delta) ** r) / 2
                tern = 1 - F(order - 1, order) * (
                    1 - (1 - order * delta / (order - 1)) ** r
                )
                assert tern < target
    return checks


def mixed_check():
    """Check the opposite-target attack by enumerating the actual copies."""
    signs = (-1, 1)
    words = list(product(signs, repeat=5))
    # A biased distribution with both target signs. The last bit is the target.
    reads = range(4)
    masks = [s for i in range(5) for s in combinations(reads, i)]
    eq = 0
    for parity in (True, False):
        prior = {
            z: 2
            + 3 * int(prod(z) > 0)
            + 2 * int(z[4] > 0)
            + int(not parity and z[2] == z[4])
            for z in words
        }
        norm = sum(prior.values())
        p = F(sum(w for z, w in prior.items() if z[4] > 0), norm)
        assert F(1, 2) < p < 1
        d = 1 - p

        def output(z):
            return prod(z[:4]) if parity or z[1] > 0 else z[2]

        def mean(s):
            return F(sum(w * prod(z[j] for j in s) for z, w in prior.items()), norm)

        def cov(s):
            return mean((*s, 4)) - mean(s) * mean((4,))

        coeff = {
            s: F(sum(output(z) * prod(z[j] for j in s) for z in words), len(words))
            for s in masks
        }
        top = coeff[tuple(reads)] * cov(tuple(reads)) / (4 * p * (1 - p))
        raw = sum(
            abs(a) * abs(cov(s))
            for u, a in coeff.items()
            for s in masks
            if 0 < len(s) < 4 and set(s) <= set(u)
        )
        for t in (F(1, 32), F(1, 8), F(1, 3), F(1, 2)):
            result = 0
            for s in masks:
                contrib = sum(
                    v
                    * w
                    * z[4]
                    * output(tuple(y[i] if i in s else z[i] for i in reads))
                    for z, v in prior.items()
                    for y, w in prior.items()
                    if y[4] != z[4]
                )
                result += t ** len(s) * (1 - t) ** (4 - len(s)) * contrib
            balanced = result / (2 * p * (1 - p) * norm**2)
            predicted = ((1 - t) ** 4 - t**4) * top
            assert abs(balanced - predicted) <= raw / d
            if parity:
                assert raw == 0 and top != 0 and balanced == predicted
            elif t < F(1, 2):
                assert raw > 0 and balanced != predicted
            eq += 1
    return eq


def weighted_check():
    """Enumerate nonuniform independent pools, including repeated labels."""
    mu = (F(1, 2), F(1, 3), F(1, 6))
    h, size = 2, 3
    labels = range(len(mu))
    seeds = {(0, 0): 2, (2, 0): 1, (0, 1): 3, (1, 1): 5, (2, 2): 1}
    prob = {s: F(w, sum(seeds.values())) for s, w in seeds.items()}
    y = {s: 3 * s[0] - 2 * s[1] + 1 for s in seeds}
    L = 2
    for s, q in prob.items():
        assert q <= L**2 * prod(mu[j] for j in s)
        for i in range(h):
            assert sum(p for a, p in prob.items() if a[i] == s[i]) <= L * mu[s[i]]
    kernel = Counter()
    direct = Counter()
    for w in product(labels, repeat=h * size):
        chance = prod(mu[j] for j in w)
        density = {
            s: prod(
                w[i * size : (i + 1) * size].count(a) / (size * mu[a])
                for i, a in enumerate(s)
            )
            for s in seeds
        }
        for u, t in density.items():
            direct[u] += chance * t
            for v, z in density.items():
                kernel[u, v] += chance * t * z
    assert all(v == 1 for v in direct.values())
    bound = (1 + F(1 + L, size)) ** h - 1
    var = 0
    for u in seeds:
        assert sum(prob[v] * abs(kernel[u, v] - 1) for v in seeds) <= bound
        assert sum(prob[v] * kernel[u, v] for v in seeds) <= 1 + bound
        for v in seeds:
            predicted = prod(
                1 + (F(int(a == b)) / mu[a] - 1) / size for a, b in zip(u, v)
            )
            assert predicted == kernel[u, v]
            var += prob[u] * prob[v] * y[u] * y[v] * (predicted - 1)
    assert 0 < var <= bound * sum(prob[u] * y[u] ** 2 for u in seeds)
    return [len(mu) ** (h * size), len(kernel), str(var)]


def power_check():
    """Test repeated Hermite nodes and the nilpotent lower bound."""

    def mul(A, B):
        return [[sum(x * y for x, y in zip(row, col)) for col in zip(*B)] for row in A]

    def power(A, j):
        B = A
        for _ in range(j - 1):
            B = mul(A, B)
        return B

    for level in range(2, 8):
        A = [
            [F(int(j // 2 == i // 2 + 1), 2) for j in range(2 * level)]
            for i in range(2 * level)
        ]
        P = power(A, level - 1)
        assert max(map(sum, P)) == 1 and max(map(sum, mul(A, P))) == 0
    count = 0
    for lam, u in product((F(-2, 3), F(1, 2), F(1, 3)), (F(1, 4), F(-1, 3))):
        A = [[lam, u], [0, lam]]
        for R, s in product((8, 24, 50), (1, 2, 5)):
            b = R - s
            slope = -b * lam ** (-b - 1)
            offset = lam ** (-b) - slope * lam
            old = power(A, R)
            new = mul(A, old)
            assert power(A, s) == [
                [offset * x + slope * y for x, y in zip(row, nxt)]
                for row, nxt in zip(old, new)
            ]
            count += 1
    return count


def extension_check():
    """Heavy extensions for every binary 2 by 2 by 2 table of zeroes and ones."""
    rows = list(product((0, 1), repeat=3))
    count = 0
    for weights in product((0, 1), repeat=len(rows)):
        p = dict(zip(rows, weights))
        for L in (1, 2, 3, 4):
            marginal = Counter()
            for row, w in p.items():
                for i, a in enumerate(row):
                    marginal[i, a] += w
            mass = sum(
                w
                for row, w in p.items()
                if all(marginal[i, a] > L for i, a in enumerate(row))
            )
            assert mass * L**3 <= sum(weights) ** 3
            count += 1
    return count


def witnesses():
    return {
        "two_thirds_times_10_to_10": list(crossings()),
        "primes_steps_ninth_power_of_ratio": list(sparse_translates()),
        "role_counts_through_64_queries": costs(32),
        "weighted_pools_pairs_variance": weighted_check(),
        "extension_tables_and_cutoffs": extension_check(),
        "adaptive_flip_experiments": flip_check(),
        "ternary_replacements": letter_check(),
        "opposite_target_laws": mixed_check(),
        "hermite_identities": power_check(),
    }
