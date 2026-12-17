"""Binary lines and reconstruction from the span of their exterior products.

Nonzero vectors are positive integers with one bit per coordinate. A line
is a sorted triple (x,y,x^y) up to order. The first pair determines it.
"""

from collections import Counter


def line(x, y):
    if type(x) is not int or type(y) is not int or min(x, y) <= 0 or x == y:
        raise ValueError("two distinct nonzero binary vectors required")
    return tuple(sorted((x, y, x ^ y)))


def wedge(x, y, n):
    """Upper triangle of x yᵀ + y xᵀ, in lexicographic order."""
    out = shift = 0
    for i in range(n - 1):
        col = (y if (x >> i) & 1 else 0) ^ (x if (y >> i) & 1 else 0)
        out |= (col >> (i + 1)) << shift
        shift += n - i - 1
    return out


def _insert(basis, v, label=0):
    """Return a dependency label, or None if the row is independent."""
    while v:
        j = v.bit_length() - 1
        if j not in basis:
            basis[j] = (v, label)
            return None
        row, code = basis[j]
        v ^= row
        label ^= code
    return label


def rank(vectors):
    basis = {}
    for v in vectors:
        _insert(basis, v)
    return len(basis)


def _reduce(v, rows):
    for row in rows:
        v = min(v, v ^ row)
    return v


def _intersection(x, n, rows):
    """Kernel basis for y ↦ x ∧ y mod W, by keeping elimination labels."""
    basis = {}
    for i in range(n):
        v = _reduce(wedge(x, 1 << i, n), rows)
        label = _insert(basis, v, 1 << i)
        if label is not None:
            yield label


def verify(lines, n):
    if type(n) is not int or n < 2:
        raise ValueError("ambient vector dimension must be an integer of at least two")
    used = set()
    clean = []
    for row in lines:
        if not isinstance(row, (tuple, list)) or len(row) != 3:
            raise ValueError("expected triples")
        if any(type(x) is not int or x <= 0 or x.bit_length() > n for x in row):
            raise ValueError("each entry must be a nonzero n-bit integer")
        if row[0] ^ row[1] ^ row[2]:
            raise ValueError("each triple must sum to zero by XOR")
        if not used.isdisjoint(row):
            raise ValueError("lines must be pairwise disjoint")
        clean.append(tuple(sorted(row)))
        used.update(row)
    return tuple(sorted(clean))


class Span:
    """The binary linear span of the given Plücker vectors."""

    def __init__(self, lines, n):
        self.lines = verify(lines, n)
        self.n = n
        self.columns = tuple(wedge(x, y, n) for x, y, _ in self.lines)
        basis = {}
        for v in self.columns:
            _insert(basis, v)
        self.rank = len(basis)
        self.rows = tuple(sorted((row for row, _ in basis.values()), reverse=True))

    def incident(self, x):
        """Basis of all y such that x ∧ y is in the span, including x itself."""
        if type(x) is not int or x < 1 or x.bit_length() > self.n:
            raise ValueError("x must be a nonzero n-bit integer")
        return tuple(_intersection(x, self.n, self.rows))

    def complete(self):
        """Find all missing lines when the span cuts out a full spread.

        A zero or multiple choice raises an error, even at an already
        covered point. This verifies uniqueness without a density test.
        """
        spread = set()
        for x in range(1, 1 << self.n):
            ker = self.incident(x)
            if len(ker) != 2:
                raise ValueError(
                    f"{x} has {(1 << (len(ker) - 1)) - 1} compatible lines"
                )
            triple = line(*ker)
            if x not in triple:
                raise ArithmeticError("the point did not belong to its own kernel")
            spread.add(triple)
        if not spread.issuperset(self.lines) or 3 * len(spread) + 1 != 1 << self.n:
            raise ArithmeticError("incomplete or inconsistent partition")
        return tuple(sorted(spread.difference(self.lines)))

    def sections(self):
        """How many hyperplanes of W contain each number of listed lines?

        Enumerate the dual of W only. The nonzero functionals on W are
        restrictions of ambient coordinate tests and their sums.
        """
        tests = {}
        for j in range(self.n * (self.n - 1) // 2):
            row = sum(((v >> j) & 1) << i for i, v in enumerate(self.columns))
            _insert(tests, row)
        if len(tests) != self.rank:
            raise ArithmeticError("row and column ranks disagree")
        codes = [0]
        for x, _ in tests.values():
            codes += [a ^ x for a in codes]
        return Counter(len(self.lines) - v.bit_count() for v in codes if v)


def omega(x):
    """Multiply every two-bit coordinate by ω with ω²=ω+1."""
    value = 0
    i = 0
    while x:
        value |= (0, 2, 3, 1)[x & 3] << i
        x >>= 2
        i += 2
    return value


def product4(x, y):
    """Multiply two symbols in F₄."""
    return (0, y, omega(y), y ^ omega(y))[x]


def field_spread(d):
    if type(d) is not int or d < 1:
        raise ValueError("d must be a positive integer")
    return tuple(sorted({line(x, omega(x)) for x in range(1, 4**d)}))


def shear(x):
    """(a,b,c) ↦ (a,b,c+ab) on three four-element coordinates."""
    return x ^ (product4(x & 3, (x >> 2) & 3) << 4)


def exceptional():
    return tuple(sorted(tuple(sorted(map(shear, row))) for row in field_spread(3)))


def boundary():
    """Seventeen disjoint lines at rank nine with no rank-preserving extension."""
    rows = list(field_spread(2))
    for p in range(4, 16):
        ap = omega(p) ^ (p >> 3)
        rows.append(line(p | 16, ap | 32))
    return tuple(sorted(rows))
