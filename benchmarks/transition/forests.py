"""Check the exact forest formula without assuming a star optimizer.

Maximize the elementary ratio bounds by dynamic programming over all
allocations of the bit budget to subtrees. Strictly bracket the predicted
crossing with exact rational arithmetic.
"""

from fractions import Fraction as F
from math import comb
from independent import tree_message
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "src/transition"))
from forest import radius  # noqa: E402
from gadgets import Bit, Matrix, attach  # noqa: E402


def worst(t, size, width):
    # All bounds use at most the indicated number of bits.
    # A row splits into one child tree and the remaining row, a bit into
    # a bit with its earlier checks and a new check with its descendants.
    bits = [None, t]
    rows = [[None] * size for _ in range(width)]
    for s in range(1, size):
        rows[1][s] = bits[s]
        candidates = [bits[s]]
        for k in range(2, min(s + 1, width)):
            value = F(0)
            for i in range(1, s - k + 2):
                a, b = bits[i], rows[k - 1][s - i]
                if a * b >= 1:
                    return None
                value = max(value, (a + b) / (1 - a * b))
            rows[k][s] = value
            candidates.append(value)
        # Reuse the zero-arity row slot for max over all arities.
        rows[0][s] = max(candidates)
        bits.append(
            max(bits[s], max(bits[i] * rows[0][s + 1 - i] for i in range(1, s + 1)))
        )
    return bits[-1]


def verify(last=18):
    count = 0
    for m in range(3, last + 1):
        for r in range(3, min(m, 8) + 1):
            lo, hi = radius(m, r, 12)
            a = worst(F(lo, 10**12), m, r)
            b = worst(F(hi, 10**12), m, r)
            assert a is not None and b is not None and a < 1 < b
            count += 1
    return count


def star_path(p, k, length):
    """The selector is the root here. Its own i*t is included once."""
    mat = Matrix()
    prev = mat.reserve(1)
    group = (Bit(),) * p
    child = Bit(arms=(group, group))
    for _ in range(length):
        current = mat.reserve(1)
        mat.rows.append([prev, current, *[Bit().emit(mat) for _ in range(p - 1)]])
        attach(mat, current, (child,) * p)
        prev = current
    center = Bit(arms=(group,) * k).emit(mat)
    mat.rows.append([prev, center, *[Bit().emit(mat) for _ in range(p - 1)]])
    assert mat.columns == 1 + p * (k + 1) + 2 * p * (p + 1) * length
    assert mat.degrees() == (p + 1, k + 1)
    return mat, center


def pair(t, p):
    """Real and imaginary parts of (1+i*t)^p by the binomial formula."""
    return tuple(
        sum(comb(p, j) * (-1) ** (j // 2) * t**j for j in range(d, p + 1, 2))
        for d in (0, 1)
    )


def star_formula(p, k, length, t):
    e, o = pair(t, p)
    f, g = pair(t, p - 1)
    T, U = o / e, g / f
    E, odd = pair(t * T**2, p)
    V = odd / E
    assert min(e, f, E) > 0
    a, b, c, d = F(1), F(0), F(0), F(1)
    for _ in range(length):
        a, b, c, d = a - U * c, b - U * d, t * V * (U * a + c), t * V * (U * b + d)
    a, b, c, d = a - U * c, b - U * d, U * a + c, U * b + d
    B = t * T**k
    prefactor = e**k * f ** (length + 1) * (E * e ** (2 * p)) ** length
    assert a * d > b * c
    # Multiply the odd state by i*t. In a full system one replaces
    # that entry by -i*t^K Z1, as in the one-column construction.
    return prefactor * (a - B * c), t * prefactor * (b - B * d)


def verify_paths():
    count = 0
    for p, t in [(2, F(5, 12)), (3, F(27, 100)), (4, F(1, 5)), (6, F(2, 15))]:
        for k in (4, 8, 32):
            for length in (0, 1, 2, 3, 6):
                mat, center = star_path(p, k, length)
                actual = tree_message(
                    mat.rows, mat.columns, t, width=p + 1, central=(center, k + 1)
                )
                pred = star_formula(p, k, length, t)
                den = t.denominator**mat.columns
                assert tuple(F(x, den) for x in actual) == pred
                count += 1
    return count


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    print(
        f"Checked both sides of {verify()} exact forest radii by dynamic programming."
    )
    print(
        f"Checked {verify_paths()} single-column transfer identities by exact contraction."
    )
