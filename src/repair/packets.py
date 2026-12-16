"""Convert a small set of collinear rays into triples and five-point repairs."""

from dataclasses import dataclass
from functools import lru_cache

from .binary import line_count, line_index, partial_line


@dataclass(frozen=True)
class Plan:
    """Each point is encoded by a ray number and a nonzero scalar."""

    holes: tuple
    extras: tuple

    def row(self, g, i):
        for j, hole in enumerate(self.holes):
            count = line_count(g) - (len(hole) == 7)
            if i < count:
                return tuple((j, x) for x in partial_line(g, hole, i))
            i -= count
        return self.extras[i]

    def index(self, g, ray, x):
        slot = line_index(g, self.holes[ray], x)
        start = 0
        for j, hole in enumerate(self.holes):
            if j == ray and slot is not None:
                return start + slot
            start += line_count(g) - (len(hole) == 7)
        for i, row in enumerate(self.extras):
            if (ray, x) in row:
                return start + i
        return None


def four_values(f, s):
    """Solve the two moment equations after normalizing z[0] = 1."""
    a = s[0] ^ s[3]
    b = s[1] ^ s[3]
    c = f.inv(s[2] ^ s[3])
    for t in range(1, 8):
        u = f.mul(a ^ f.mul(b, t), c)
        z = (1, t, u, 1 ^ t ^ u)
        if all(z) and len(set(z)) == 4:
            return z
    raise AssertionError("all seven choices excluded")


def fano():
    """Indices of the three satellites and a distinct pivot in each row."""
    lines = [(i, j, i ^ j) for i in range(1, 8) for j in range(i + 1, 8) if j < (i ^ j)]

    def assign(index, chosen):
        if index == len(lines):
            return chosen
        for pivot in lines[index]:
            if pivot not in chosen:
                rest = assign(index + 1, chosen + (pivot,))
                if rest is not None:
                    return rest
        return None

    return tuple(zip(lines, assign(0, ())))


FANO = fano()


def layout(f, s):
    if len(s) == 3:
        yield (1, 2, 3), 1, 1
        yield (1, 2, 3), 2, 2
    elif len(s) == 4:
        for i, z in enumerate(four_values(f, s)):
            yield tuple(j for j in range(1, 5) if j != i + 1), (i + 1) % 4 + 1, z
    elif len(s) == 7:
        for (u, v, w), pivot in FANO:
            product = f.mul(f.mul(u, v), w)
            yield (u, v, w), pivot, f.mul(product, product)


def outside_span(a, b):
    return next(x for x in range(1, 5) if x not in (a, b, a ^ b))


@lru_cache(maxsize=2048)
def packet(f, s):
    if len(s) <= 1:
        return Plan(((),) * (1 + len(s)), ())
    values = [[] for _ in range(1 + len(s))]
    rows = []
    for satellites, pivot, z in layout(f, s):
        row = {0: z}
        for j in satellites:
            t, u = (s[k - 1] for k in satellites if k != j)
            v = s[j - 1]
            row[j] = f.mul(z, f.inv(f.mul(t ^ v, u ^ v)))
        rows.append((row, pivot))
        for j, x in row.items():
            values[j].append(x)
    extras = []
    # In a four-ray group complete the two satellite values to three.
    for j in range(len(values)):
        if len(values[j]) == 2:
            a, b = values[j]
            values[j].append(a ^ b)
    for row, pivot in rows:
        a = row[pivot]
        values[pivot].remove(a)
        b, c = values[pivot]
        x = outside_span(b, c)
        values[pivot].extend((x, x ^ a))
        extras.append(
            ((pivot, x), (pivot, x ^ a))
            + tuple((j, v) for j, v in row.items() if j != pivot)
        )
    for j, v in enumerate(values):
        if len(v) == 3:
            a, b, _ = v
            x = outside_span(a, b)
            values[j] = [a, b, x, x ^ a ^ b]
    return Plan(tuple(tuple(v) for v in values), tuple(extras))
