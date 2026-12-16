"""Exact rational decisions for randomized deletion.

All bit sets in the sampling tree are local to the reduced system. Column
indices in the input, in pinned problems and in codewords are never conflated.
A random source must provide randrange(n) uniform on range(n).
"""

import math
from bisect import bisect_right
from collections import deque
from dataclasses import dataclass
from fractions import Fraction as F


def bits(mask):
    while mask:
        pivot = mask & -mask
        yield pivot.bit_length() - 1
        mask ^= pivot


def coin(rng, probability):
    if not 0 <= probability <= 1:
        raise ArithmeticError("invalid coin probability")
    return rng.randrange(probability.denominator) < probability.numerator


class Uniform:
    """Compare a single lazy uniform point in [0, cap) with exact thresholds."""

    def __init__(self, rng, cap):
        self.rng = rng
        self.cap = cap
        self.digits, self.precision = 0, 0

    def below(self, threshold):
        top = threshold.numerator * self.cap.denominator
        bottom = threshold.denominator * self.cap.numerator
        while True:
            if (self.digits + 1) * bottom <= top << self.precision:
                return True
            if self.digits * bottom >= top << self.precision:
                return False
            self.digits = (self.digits << 32) + self.rng.randrange(1 << 32)
            self.precision += 32


class Choice:
    """One exact categorical draw with an optional zero-payoff remainder."""

    def __init__(self, weighted, *, total=None):
        self.items = [(p, item) for p, item in weighted if p]
        if any(p < 0 for p, _ in self.items):
            raise ArithmeticError("negative probability")
        self.mass = sum((p for p, _ in self.items), F(0))
        if total is None:
            total = self.mass
        if total < self.mass:
            raise ArithmeticError("overfull probability table")
        denominator = math.lcm(
            total.denominator, *(p.denominator for p, _ in self.items)
        )
        self.total = int(total * denominator)
        self.ends = []
        end = 0
        for p, _ in self.items:
            end += p.numerator * (denominator // p.denominator)
            self.ends.append(end)

    def draw(self, rng):
        if not self.total:
            return None
        index = bisect_right(self.ends, rng.randrange(self.total))
        return self.items[index][1] if index < len(self.items) else None


def reduce_checks(rows, weights):
    """Eliminate zero activities, forced zero bits and equality constraints.

    Return the remaining rows, the contracted weights and the exact product
    of free factors. A merge XORs the two incidence columns. It does not
    simply take their union.
    """
    weights = list(weights)
    checks = [{j for j in row if weights[j]} for row in rows]
    incidence = [set() for _ in weights]
    for i, row in enumerate(checks):
        for j in row:
            incidence[j].add(i)
    queue = deque(i for i, row in enumerate(checks) if 0 < len(row) <= 2)
    while queue:
        row = checks[queue.popleft()]
        if not row:
            continue
        if len(row) == 1:
            (j,) = row
            keep = None
        else:
            keep, j = sorted(row, key=lambda k: (-len(incidence[k]), k))
            weights[keep] *= weights[j]
        for i in incidence[j]:
            checks[i].remove(j)
            if keep is not None:
                checks[i] ^= {keep}
                incidence[keep] ^= {i}
            if 0 < len(checks[i]) <= 2:
                queue.append(i)
        incidence[j].clear()
        weights[j] = F(0)

    factor = F(1)
    mapping = {}
    active = []
    for j, weight in enumerate(weights):
        if incidence[j]:
            mapping[j] = len(active)
            active.append(weight)
        elif weight:
            factor *= 1 + weight
    return [[mapping[j] for j in sorted(row)] for row in checks if row], active, factor


def add_angle(x, y):
    """tan(arctan(x) + arctan(y)) in the first quadrant."""
    if x * y >= 1:
        raise ArithmeticError("the angular sum reaches a tangent pole")
    return (x + y) / (1 - x * y)


def remove_angle(x, y):
    return (x - y) / (1 + x * y)


@dataclass
class Work:
    decisions: int = 0
    charges: int = 0
    steps: int = 0
    skipped: int = 0


class Deletion:
    """Sample a log-series term, using disjoint rows for an integral packing.

    Input activities must pass the trimmed angle test. The public CLI checks
    this on the original instance. Pinning sites and reducing checks preserve
    the hypothesis. The default control variate removes the first two degrees.
    """

    def __init__(self, rows, weights, *, prefix=2, radii=None):
        if prefix not in (0, 2):
            raise ValueError("the exact prefix must be 0 or 2")
        self.prefix = prefix
        original = rows
        rows, self.weights, self.factor = reduce_checks(rows, weights)
        if radii is None:
            self.s = list(map(abs, self.weights))
            self.phases = [1 if w > 0 else -1 for w in self.weights]
        else:
            support, self.s, _ = reduce_checks(original, radii)
            if support != rows or len(self.s) != len(self.weights):
                raise ArithmeticError("the activity and envelope supports disagree")
            self.phases = [w / s for w, s in zip(self.weights, self.s)]
        self.columns = [0] * len(self.s)
        self.rows = []
        self.tangents = []
        self.classes = []
        self._angles = {}
        self._forks = {}
        for i, row in enumerate(rows):
            tangent, mask = F(0), 0
            groups = {}
            for j in row:
                tangent = add_angle(tangent, self.s[j])
                mask |= 1 << j
                self.columns[j] |= 1 << i
                groups[self.s[j]] = groups.get(self.s[j], 0) | (1 << j)
            if len(row) < 3 or remove_angle(tangent, min(self.s[j] for j in row)) > 1:
                raise ArithmeticError("invalid reduced row")
            self.tangents.append(tangent)
            self.rows.append(mask)
            self.classes.append(tuple(groups.items()))

        self.constant = F(0)
        seen = {}
        self.initial = []
        self.delta = []
        self.costs = []
        self.starts = []
        for j, column in enumerate(self.columns):
            if prefix:
                self.constant += self.weights[j] * seen.get(column, 0)
                seen[column] = seen.get(column, 0) + self.weights[j]
            # After j is deleted the chosen rows cannot share another variable.
            neighbours = sorted(
                (remove_angle(self.tangents[i], self.s[j]), i) for i in bits(column)
            )
            used, packing, delta = 0, 0, self.s[j]
            for u, i in neighbours:
                other = self.rows[i] ^ (1 << j)
                if not used & other:
                    used |= other
                    packing |= 1 << i
                    delta *= u
            if not (packing and 0 < delta < F(1, 2)):
                raise ArithmeticError("failed to obtain a core contribution bound")
            self.initial.append((1 << j, column, packing))
            self.delta.append(delta)
            self.costs.append(delta / (1 - delta))
            self.starts.append(max(prefix + 1, 1 + packing.bit_count()))
        self.selector = Choice(
            (cost / self.starts[j], j) for j, cost in enumerate(self.costs)
        )
        self.scale = self.selector.mass
        self._moves = {}

    def bias(self, cutoff):
        """Absolute bias from stopping after cutoff charged factors."""
        if cutoff is None:
            return F(0)
        if cutoff < self.prefix:
            raise ValueError("cutoff must cover the exact prefix")
        return sum(
            (c / max(cutoff + 1, d) for c, d in zip(self.costs, self.starts)), F(0)
        )

    def tangent(self, i, remaining):
        """Cache by multiplicities. Deleting equal weights gives the same angle."""
        groups = self.classes[i]
        counts = tuple((mask & remaining).bit_count() for _, mask in groups)
        key = i, counts
        if key not in self._angles:
            value = F(0)
            for (s, _), n in zip(groups, counts):
                power = s
                while n:
                    if n & 1:
                        value = add_angle(value, power)
                    n //= 2
                    if n:
                        power = add_angle(power, power)
            if len(self._angles) >= 8192:
                self._angles.clear()
            self._angles[key] = value
        return self._angles[key]

    def jump(self, state, rng, work):
        """Skip a run of uncharged branches at a packed pivot in one search.

        Conditional on reaching a remaining suffix, the probability of
        skipping its first column is the ratio of successive tangents.
        Their product is just the final tangent divided by the first.
        """
        deleted, query, packing = state
        i = next(bits(packing))
        remaining = self.rows[i] & ~deleted
        if not remaining:
            return None
        point = Uniform(rng, self.tangent(i, remaining))
        lo, hi = 0, remaining.bit_length() - 1
        while lo < hi:
            mid = (lo + hi) // 2
            after = remaining & ~((1 << (mid + 1)) - 1)
            if point.below(self.tangent(i, after)):
                lo = mid + 1
            else:
                hi = mid
        j = lo
        skip = remaining & ((1 << j) - 1)
        work.skipped += skip.bit_count()
        work.decisions += skip.bit_count()
        deleted |= skip
        reduced = deleted | (1 << j)
        v = self.tangent(i, remaining ^ skip)
        u = self.tangent(i, remaining ^ skip ^ (1 << j))
        # Given that we did not skip j, the odds of fork vs switch are uv.
        key = v, u
        if key not in self._forks:
            if len(self._forks) >= 8192:
                self._forks.clear()
            self._forks[key] = u * v / (1 + u * v)
        if coin(rng, self._forks[key]):
            extra = (reduced, self.columns[j], 1 << i)
            return -self.phases[j], 1, (extra, (deleted, query, packing))
        switched = query ^ self.columns[j]
        take = (reduced, switched, packing ^ (1 << i))
        return self.phases[j], 1, (take,) if switched else ()

    def moves(self, state):
        """A move has a sign, a degree increment, and zero to two children.

        An integer state is the outer log-derivative column. A triple is a
        deleted-column mask, a query syndrome, and a packing of the query.
        For an empty packing the query cap is one.
        """
        if state in self._moves:
            return self._moves[state]
        if isinstance(state, int):
            j = state
            sign = self.phases[j]
            child = self.initial[j]
            moves = [
                (1 - self.delta[j], (sign, 1, (child,))),
                (self.delta[j], (-sign, 1, (child, j))),
            ]
        else:
            deleted, query, packing = state
            i = next(bits(packing or query))
            adjacent = self.rows[i]
            remaining = adjacent & ~deleted
            if not remaining:
                return Choice([], total=1)
            j = next(bits(remaining))
            sign = self.phases[j]
            v = self.tangent(i, remaining)
            if not 0 < v <= 1:
                raise ArithmeticError("query violates its angular budget")
            u = remove_angle(v, self.s[j])
            cap = v if packing else F(1)
            reduced = deleted | (1 << j)
            switched = query ^ self.columns[j]
            keep = (reduced, query, packing or (1 << i))
            take = (reduced, switched, packing & ~(1 << i))
            extra = (reduced, self.columns[j], 1 << i)
            moves = [
                (u / cap, (1, 0, (keep,))),
                (self.s[j] / cap, (sign, 1, (take,) if switched else ())),
                (self.s[j] * u, (-sign, 1, (extra, state))),
            ]
        table = Choice(moves, total=1)
        # Reuse common calls without storing an exponentially large tree.
        if len(self._moves) >= 8192:
            self._moves.clear()
        self._moves[state] = table
        return table

    def multiply(self, value, phase, degree, rng):
        return value * phase

    def trial(self, rng, work, cutoff=None):
        """Return -1, 0 or 1. Its mean times scale is the requested log tail.

        Each successful draw at degree d survives with probability min(1,l/d).
        Running this test one charge at a time avoids generating a long path
        just to discard it. Both children draw on the same degree counter.
        """
        j = self.selector.draw(rng)
        if j is None:
            return 0
        start = self.starts[j]
        pending = [j]
        sign, degree = 1, 0
        while pending:
            state = pending.pop()
            work.decisions += 1
            if (
                not isinstance(state, int)
                and state[2]
                and self.rows[next(bits(state[2]))].bit_count() >= 12
            ):
                move = self.jump(state, rng, work)
            else:
                move = self.moves(state).draw(rng)
            if move is None:
                return 0
            phase, charge, children = move
            if charge:
                degree += 1
                work.charges += 1
                if cutoff is not None and degree > cutoff:
                    return 0
                if degree > start and rng.randrange(degree) == 0:
                    return 0
                sign = self.multiply(sign, phase, degree, rng)
            pending.extend(reversed(children))
        if degree <= self.prefix:
            return 0
        if degree < start:
            raise ArithmeticError("draw finished below the packing degree")
        return sign
