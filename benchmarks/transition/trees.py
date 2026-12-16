"""Bracket the first crossing of two identical binary trees at width three.

The two integers lo and hi enclose a magnitude at a fixed dyadic scale.
The positive recurrence is monotone as long as every previous ratio is < 1.
No floating-point sign is used. Small trees can also be emitted as JSON.
"""

import argparse
from fractions import Fraction as F
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "src/transition"))
from gadgets import Bit, Matrix  # noqa: E402

ARTIFACT = Path(__file__).with_name("reference") / "trees.json"
GRID = 10**18


def side(t, depth, strict=False):
    """Sign of the first crossing test. Demand the actual sign at endpoints."""
    precision = 160
    while True:
        scale = 1 << precision
        lo = t.numerator * scale // t.denominator
        hi = -(-t.numerator * scale // t.denominator)
        for _ in range(depth):
            if lo >= scale:
                if strict:
                    raise ArithmeticError("an earlier level already reached the pole")
                return -1
            if hi >= scale:
                break
            # t * (2 x / (1 - x^2))^2 evaluated at the two directed endpoints.
            top = 4 * t.numerator * scale**3
            lo = top * lo**2 // (t.denominator * (scale**2 - lo**2) ** 2)
            hi = -(-top * hi**2 // (t.denominator * (scale**2 - hi**2) ** 2))
        else:
            if hi < scale:
                return 1
            if lo > scale:
                return -1
        precision *= 2
        if precision > 2560:
            raise ArithmeticError("inconclusive grid comparison")


def bracket(depth):
    left, right = 0, 3 * GRID // 4
    while right - left > 1:
        midpoint = (left + right) // 2
        if side(F(midpoint, GRID), depth) > 0:
            left = midpoint
        else:
            right = midpoint
    if not (
        side(F(left, GRID), depth, True) == 1
        and side(F(right, GRID), depth, True) == -1
    ):
        raise ArithmeticError("endpoint sign check failed")
    return {
        "depth": depth,
        "columns": 2 * (4 ** (depth + 1) - 1) // 3,
        "lower": f"0.{left:018d}",
        "upper": f"0.{right:018d}",
    }


def tree(depth):
    bit = Bit()
    for _ in range(depth):
        bit = Bit(arms=((bit, bit),) * 2)
    matrix = Matrix()
    matrix.rows.append([bit.emit(matrix), bit.emit(matrix)])
    return matrix


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--depth", type=int, help="a positive tree depth")
    parser.add_argument(
        "--emit",
        choices=("lower", "upper"),
        help="print a full instance at an endpoint",
    )
    parser.add_argument(
        "--generate", action="store_true", help="print the table as JSON"
    )
    args = parser.parse_args()
    if args.depth is not None:
        if args.depth < 1:
            parser.error("depth must be positive")
        data = bracket(args.depth)
        if args.emit:
            value = data[args.emit]
            matrix = tree(args.depth)
            data = {"rows": matrix.rows, "activities": [[0, value]] * matrix.columns}
        print(json.dumps(data))
    else:
        if args.emit:
            parser.error("--emit needs --depth")
        data = [bracket(d) for d in range(1, 17)]
        if args.generate:
            print(json.dumps(data, indent=2))
        elif json.loads(ARTIFACT.read_text()) != data:
            raise AssertionError("the tree brackets differ from the archive")
        else:
            print("16 signed tree brackets reproduced. Last:", data[-1])


if __name__ == "__main__":
    main()
