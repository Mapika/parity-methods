"""Rigorous complex zero radius for binary parity checks on incidence forests.

The input size is an upper bound on the number of bits, not the number
of vertices. The algorithm evaluates the extremal star with directed
rounding, in logarithmically many operations per trigonometric power.
"""

import argparse
from fractions import Fraction as F
import json


def level(t, size, width, precision):
    """Return −1 before the optimal radius, +1 after, 0 if unresolved."""
    if not 0 < t < 1:
        raise ValueError("the test point must be in (0,1)")
    if width < 3 or size < 3:
        return -1
    p = min(width - 1, size - 1)
    groups, rem = divmod(size - 1, p)
    unit = 1 << precision

    def side(up):
        # Round all positive operations in the same direction.
        def divide(a, b):
            return -(-a // b) if up else a // b

        s = divide(t.numerator * unit, t.denominator)
        if not s:
            return -1
        # A gain at least this large already gives a root at or before t.
        cap = -(-(unit**2) // s) + 1

        def add(a, b):
            denom = unit**2 - a * b
            if denom <= 0:
                return cap
            return min(cap, divide((a + b) * unit**2, denom))

        def multiply(a, b):
            return min(cap, divide(a * b, unit))

        def repeat(x, n, operation, identity):
            value = identity
            while n:
                if n & 1:
                    value = operation(value, x)
                n >>= 1
                if n:
                    x = operation(x, x)
            return value

        top = repeat(s, p, add, 0)
        tail = repeat(s, rem, add, 0)
        gain = repeat(max(unit, top), groups, multiply, unit)
        product = s * multiply(gain, max(unit, tail))
        return (product > unit**2) - (product < unit**2)

    if side(False) > 0:
        return 1
    if side(True) < 0:
        return -1
    return 0


def radius(size, width, digits=18):
    """Return integer bounds in units of 10^-digits, with strict signs
    for nontrivial inputs. Allow two units if the root is on the mesh.
    """
    if size < 1 or width < 1 or digits < 1:
        raise ValueError("use positive size, width and digit count")
    unit = 10**digits
    if size < 3 or width < 3:
        return unit, unit
    precision = 64 + unit.bit_length() + size.bit_length() * 3
    lo, hi = 0, unit
    while hi - lo > 2:
        mid = (lo + hi) // 2
        # An exact equality can cause indefinite refinement. Test two
        # different interior points so at least one sign resolves.
        for point in (mid, mid + 1):
            side = level(F(point, unit), size, width, precision)
            if side:
                if side < 0:
                    lo = point
                else:
                    hi = point
                break
        else:
            precision *= 2
    if hi - lo == 2:
        side = level(F(lo + 1, unit), size, width, precision)
        if side < 0:
            lo += 1
        if side > 0:
            hi -= 1
    return lo, hi


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bits", type=int, required=True, help="bit budget")
    parser.add_argument("--width", type=int, default=3, help="maximum row weight")
    parser.add_argument("--digits", type=int, default=18, help="decimal places")
    args = parser.parse_args()
    try:
        lo, hi = radius(args.bits, args.width, args.digits)

        def decimal(n):
            whole, frac = divmod(n, 10**args.digits)
            return f"{whole}.{frac:0{args.digits}d}"

        print(
            json.dumps(
                {
                    "bits": args.bits,
                    "width": args.width,
                    "lower": decimal(lo),
                    "upper": decimal(hi),
                },
                indent=2,
            )
        )
    except ValueError as ex:
        parser.error(str(ex))


if __name__ == "__main__":
    main()
