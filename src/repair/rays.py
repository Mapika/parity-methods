"""Index the collinear groups in projective space from either direction."""

from dataclasses import dataclass
from functools import lru_cache


@dataclass(frozen=True)
class Group:
    """Ray 0 has direction B, others have directions A + s² B."""

    a: int
    b: int
    parameters: tuple

    def directions(self, f):
        return (self.b,) + tuple(
            self.a ^ f.vec(f.mul(s, s), self.b) for s in self.parameters
        )

    def coefficient(self, f):
        # The linear form sends B to 1 and A to a digit outside all s².
        excluded = {f.mul(s, s) for s in self.parameters}
        return next(v for v in range(len(excluded) + 1) if v not in excluded)

    def lift(self, f, t):
        if not t:
            return self
        shift = 4 * f.g
        return Group(
            self.a | (f.vec(self.coefficient(f), t) << shift),
            self.b | (t << shift),
            self.parameters,
        )

    def locate(self, f, x):
        for i, direction in enumerate(self.directions(f)):
            c = f.ratio(x, direction)
            if c is not None:
                return i, c
        raise AssertionError("incorrect projective group")


def residual(q, d):
    """The number of rays outside full groups of five, d in 1..4."""
    if d == 1:
        return 1
    if d == 2:
        return 8 if q % 5 == 2 else 4
    if d == 3:
        return 2 if q % 5 == 2 else 8
    return 0


def grid_size(q):
    return (q * q + 1) // 5


def grouped(q, d):
    return ((q**d - 1) // (q - 1) - residual(q, d)) // 5


def line(f, a, b, values):
    """Turn five directions a+t*b into a central ray and four satellites."""
    if values[-1] is None:
        return Group(a, b, tuple(f.root(t) for t in values[:-1]))
    pivot = values[0]
    return Group(
        b,
        a ^ f.vec(pivot, b),
        tuple(f.root(f.inv(t ^ pivot)) for t in values[1:]),
    )


def grid(f, a, b, c, i):
    """Group i in {c+x*a+y*b} and the point at infinity b."""
    q = f.q
    e = q % 5
    k = (q * e + 1) // 5
    if i < k:
        # Successive batches of e positions per row fill k columns cyclically.
        cells = [(i + j * k) // e for j in range(5)]
        if i == k - 1:
            cells[-1] = None
        return line(f, c ^ f.vec(i, a), b, cells)
    y, group = divmod(i - k, (q - e) // 5)
    first = (y + 1) * e
    cells = [
        (first + j) % k if j < k - e else j + e for j in range(5 * group, 5 * group + 5)
    ]
    return line(f, c ^ f.vec(y, b), a, cells)


def grid_index(q, x, y):
    """Normalized affine coordinates, or x=None for the infinity point."""
    e = q % 5
    k = (q * e + 1) // 5
    if x is None:
        return k - 1
    if x < k:
        j = (x - (y + 1) * e) % k
        if j >= k - e:
            return x
    else:
        j = x - e
    return k + y * ((q - e) // 5) + j // 5


@lru_cache(maxsize=4096)
def base_group(f, d, i):
    """Dimensions up to four. A residual group follows all the regular ones."""
    q = f.q
    if d == 1:
        return Group(0, 1, ())
    if d == 4:
        # One plane per point (1,t) or (0,1) of the common line.
        t, slot = divmod(i, grid_size(q))
        a, b = (q, 1 | (q * t)) if t < q else (1, q)
        return grid(f, a, b, b * q * q, slot)
    if d == 3:
        if i < grid_size(q):
            return grid(f, q, 1, q * q, i)
        i -= grid_size(q)
    tail = residual(q, d)
    if i == (q + (d == 2) - tail) // 5:
        return Group(1, q, tuple(range(1, tail)))
    # Reserve infinity and t = 1,...,tail-1 for the special group.
    # In a plane t = 0 already belongs to the affine grid.
    first = 5 * i
    values = []
    for j in range(first, first + 5):
        t = 0 if d == 2 and j == 0 else j + tail - (d == 2)
        values.append(f.mul(t, t))
    return line(f, 1, q, values)


def base_index(f, d, point):
    """The group of the ray containing a nonzero vector in d ≤ 4."""
    if d == 1:
        return 0
    q = f.q
    x, y, z, w = ((point >> (f.g * i)) & (q - 1) for i in range(4))
    if d == 4:
        if w or z:
            k = f.inv(z or w)
            if z:
                t = f.mul(w, k)
                a, b = y ^ f.mul(t, x), x
            else:
                t, a, b = q, x, y
            return t * grid_size(q) + grid_index(q, f.mul(a, k), f.mul(b, k))
        t = f.mul(y, f.inv(x)) if x else q
        return t * grid_size(q) + grid_index(q, None, None)
    if d == 3 and z:
        k = f.inv(z)
        return grid_index(q, f.mul(y, k), f.mul(x, k))
    if d == 3 and not y:
        return grid_index(q, None, None)
    tail = residual(q, d)
    if not x:
        return grouped(q, d)
    t = f.root(f.mul(y, f.inv(x)))
    if 0 < t < tail:
        return grouped(q, d)
    j = 0 if t == 0 else t - tail + (d == 2)
    return (grid_size(q) if d == 3 else 0) + j // 5
