"""Independent polynomial arithmetic and direct checks of individual XOR witnesses."""

from functools import lru_cache, reduce
from itertools import combinations
from operator import xor


@lru_cache(maxsize=131072)
def product(a, b, polynomial):
    """Polynomial convolution followed by long division."""
    terms = [a << i for i in range(b.bit_length()) if b >> i & 1]
    result = reduce(xor, terms, 0)
    while result.bit_length() >= polynomial.bit_length():
        result ^= polynomial << (result.bit_length() - polynomial.bit_length())
    return result


def digits(x, g, d):
    return tuple((x >> (j * g)) & ((1 << g) - 1) for j in range(d))


def plane(a, b, c, e, g, d, p):
    """Test the binary sum and all minors through one nonzero entry."""
    if len({a, b, c, e}) != 4 or a ^ b ^ c ^ e:
        return False
    x = digits(a ^ b, g, d)
    y = digits(a ^ c, g, d)
    i = next(k for k in range(d) if x[k])
    return all(
        product(x[i], y[j], p) == product(x[j], y[i], p) for j in range(d) if i != j
    )


def valid(row, j, g, d, p):
    """The first two positions are the split pivot for a five-set."""
    if len(set(row)) != len(row) or j in row or reduce(xor, row, 0) != j:
        return False
    if len(row) == 3:
        return plane(j, *row, g, d, p)
    if len(row) == 5:
        x, y, b, c, e = row
        a = j ^ x ^ y
        return plane(j, x, y, a, g, d, p) and plane(a, b, c, e, g, d, p)
    return False


def rank(rows):
    pivot = {}
    for x in rows:
        while x and x.bit_length() in pivot:
            x ^= pivot[x.bit_length()]
        if x:
            pivot[x.bit_length()] = x
    return len(pivot)


def expand(a, vector, g, p):
    return sum(product(a, b, p) << (j * g) for j, b in enumerate(vector))


def weights(g, d, p):
    """Enumerate *all* weight-four dual checks through zero by column sums.

    Columns are the constant, d coordinates, and all pair products, with
    one bit for each binary basis component. The first coordinates force
    any triple to have the form x,y,x XOR y.
    """
    n = 1 << (g * d)
    columns = []
    for x in range(n):
        coords = digits(x, g, d)
        h = sum(
            product(a, b, p) << (g * i)
            for i, (a, b) in enumerate(combinations(coords, 2))
        )
        columns.append(1 + 2 * x + 2 * n * h)
    degrees = [0] * n
    for x in range(1, n):
        for y in range(x + 1, n):
            z = x ^ y
            if z > y and not (1 ^ columns[x] ^ columns[y] ^ columns[z]):
                assert plane(0, x, y, z, g, d, p)
                for v in (x, y, z):
                    degrees[v] += 1
    assert min(degrees[1:]) == max(degrees[1:]) == (1 << (g - 1)) - 1
    return rank(columns), sum(degrees) // 3


def check_rows(g, d, p):
    """Generate an independent bit-check presentation on each affine line.

    A binary affine function on a line is determined by the value at zero
    and on a basis. For every other point impose the resulting relation.
    """
    f = 1 << g
    n = f**d
    for i in range(d):
        for x in range(f**i, 2 * f**i):
            w = digits(x, g, d)
            ray = [expand(c, w, g, p) for c in range(f)]
            for j in range(n):
                if (j >> (g * i)) & (f - 1):
                    continue
                for c in range(3, f):
                    if c.bit_count() < 2:
                        continue
                    row = 1 << (j ^ ray[c])
                    if not c.bit_count() % 2:
                        row ^= 1 << j
                    for t in range(g):
                        if (c >> t) & 1:
                            row ^= 1 << (j ^ ray[1 << t])
                    yield row


def polynomial_collisions(d):
    """Exact low-degree exponent test in the semilinear classification."""
    from math import gcd

    n = (1 << d) - 1
    index = gcd(d, n)
    by_character = {}
    for r in range(4):
        for bits in combinations(range(d), r):
            slot = sum(1 << i for i in bits) % (n // index)
            by_character.setdefault(slot, []).append(bits)
    return sorted(values for values in by_character.values() if len(values) > 1)
