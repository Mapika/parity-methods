"""Binary extension fields and partial spreads in their additive groups.

A field element is a polynomial in the low g bits. A vector is a
concatenation of such digits, with the first coordinate in the low bits.
"""

from dataclasses import dataclass
from functools import lru_cache


def remainder(a, b):
    while a.bit_length() >= b.bit_length():
        a ^= b << (a.bit_length() - b.bit_length())
    return a


def coprime(a, b):
    while b:
        a, b = b, remainder(a, b)
    return a == 1


def multiply(a, b, polynomial, q):
    out = 0
    while b:
        if b & 1:
            out ^= a
        b >>= 1
        a <<= 1
        if a & q:
            a ^= polynomial
    return out


def irreducible(g, polynomial):
    """Exclude any irreducible factor of degree at most g/2."""
    q = 1 << g
    if not q < polynomial < 2 * q or not polynomial & 1:
        return False
    x = 2
    for _ in range(g // 2):
        x = multiply(x, x, polynomial, q)
        if not coprime(x ^ 2, polynomial):
            return False
    return True


@lru_cache(maxsize=256)
def modulus(g):
    return next(p for p in range((1 << g) + 1, 2 << g, 2) if irreducible(g, p))


@dataclass(frozen=True)
class Field:
    g: int
    polynomial: int | None = None

    def __post_init__(self):
        if self.g < 2:
            raise ValueError("use at least two bits per field element")
        if self.polynomial is None:
            object.__setattr__(self, "polynomial", modulus(self.g))
        elif not irreducible(self.g, self.polynomial):
            raise ValueError("supply an irreducible binary polynomial of degree g")

    @property
    def q(self):
        return 1 << self.g

    @lru_cache(maxsize=65536)
    def mul(self, a, b):
        if not (0 <= a < self.q and 0 <= b < self.q):
            raise ValueError("field element outside the selected field")
        return multiply(a, b, self.polynomial, self.q)

    def power(self, a, exponent):
        if exponent < 0:
            raise ValueError("use a nonnegative exponent")
        result = 1
        while exponent:
            if exponent & 1:
                result = self.mul(result, a)
            exponent >>= 1
            a = self.mul(a, a)
        return result

    @lru_cache(maxsize=8192)
    def inv(self, a):
        if not a:
            raise ZeroDivisionError("the zero scalar has no inverse")
        return self.power(a, self.q - 2)

    @lru_cache(maxsize=8192)
    def root(self, a):
        return self.power(a, self.q // 2)

    def vec(self, a, x):
        """Scale a packed vector by one field element."""
        if x < 0:
            raise ValueError("a vector must be nonnegative")
        result = shift = 0
        mask = self.q - 1
        while x:
            result |= self.mul(a, x & mask) << shift
            shift += self.g
            x >>= self.g
        return result

    def ratio(self, x, w):
        """Return c such that x = c times w, or None if they are independent."""
        if not w:
            raise ValueError("use a nonzero direction")
        i = ((w & -w).bit_length() - 1) // self.g * self.g
        mask = self.q - 1
        c = self.mul((x >> i) & mask, self.inv((w >> i) & mask))
        return c if x == self.vec(c, w) else None


def reduce_vector(pivots, x):
    result = 0
    while x:
        j = x.bit_length() - 1
        if j not in pivots:
            break
        v, label = pivots[j]
        x ^= v
        result ^= label
    return x, result


@lru_cache(maxsize=2048)
def basis(g, hole):
    """A binary change of coordinates and its inverse in echelon form."""
    if len(hole) == 4:
        a, b, c, _ = hole
        initial = [a ^ b, a ^ c, a]  # 4,5,6,7 map to the prescribed hole
    elif len(hole) == 7:
        initial = list(hole)
    elif not hole:
        initial = []
    else:
        raise ValueError("expected an empty hole, a coset of four, or seven points")
    columns = []
    pivots = {}
    for x in initial + [1 << i for i in range(g)]:
        v, label = reduce_vector(pivots, x)
        if v:
            pivots[v.bit_length() - 1] = v, label ^ (1 << len(columns))
            columns.append(x)
    return tuple(columns), pivots


def convert(columns, x):
    result = 0
    while x:
        bit = x & -x
        result ^= columns[bit.bit_length() - 1]
        x ^= bit
    return result


# Multiplication by α and by 1+α on binary blocks of size two or three.
SMALL = {2: (0, 2, 3, 1), 3: (0, 2, 4, 6, 3, 1, 7, 5)}
BLOCK = {}
for size, values in SMALL.items():
    for tag in (1, 2, 3):
        table = tuple(
            (v if tag & 2 else 0) ^ (i if tag & 1 else 0) for i, v in enumerate(values)
        )
        BLOCK[size, tag, False] = table
        BLOCK[size, tag, True] = tuple(table.index(i) for i in range(len(table)))


def apply_blocks(dim, tag, x, inverse=False):
    """Apply I, A or I+A. Both A and I+A have full rank."""
    shift = result = 0
    while shift < dim:
        size = 3 if (dim - shift) % 2 else 2
        table = BLOCK[size, tag, inverse]
        result |= table[(x >> shift) & ((1 << size) - 1)] << shift
        shift += size
    return result


def line_count(g):
    return ((1 << g) - (5 if g % 2 else 1)) // 3


def partial_line(g, hole, i):
    """Index a largest partial line spread with the requested unused points.

    A hole of seven is obtained by suppressing the first triple as well.
    The public constructor checks dimensions and indices before calling.
    """
    if len(hole) == 7:
        i += 1
    if i == 0:
        row = (1, 2, 3)
    else:
        r = 2 + g % 2
        while i >= line_count(r + 2):
            r += 2
        t = i - line_count(r)
        row = tuple((tag << r) | apply_blocks(r, tag, t) for tag in (1, 2, 3))
    if not hole:
        return row
    columns, _ = basis(g, hole)
    return tuple(convert(columns, x) for x in row)


def line_index(g, hole, x):
    """Invert partial_line. Return None on a hole."""
    if hole:
        _, pivots = basis(g, hole)
        x = reduce_vector(pivots, x)[1]
    if x < 4:
        return 0 if x and len(hole) != 7 else None
    if g % 2 and x < 8:
        return None
    r = x.bit_length()
    r -= 2 - ((g - r) % 2)
    t = apply_blocks(r, x >> r, x & ((1 << r) - 1), True)
    return line_count(r) + t - (len(hole) == 7)
