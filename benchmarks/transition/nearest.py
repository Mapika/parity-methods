"""Rigorous closest-zero certificates for complete emitted matrices.

Eliminate the original parity checks and enumerate every word. To count
zeros in a disk, square the roots until one coefficient dominates on the
circle. The argument uses only integer arithmetic and Rouche's theorem.
"""

import argparse
from fractions import Fraction as F
import json
from pathlib import Path
import sys

from independent import linear_forms, sphere, tree_message

ROOT = Path(__file__).resolve().parents[2]
REFERENCE = Path(__file__).with_name("reference") / "nearest.json"
sys.path.insert(0, str(ROOT / "src/transition"))
from window import Window, cnf_cost, calibrate  # noqa: E402


def histogram(matrix):
    """Enumerate the kernel by a Gray code on a basis obtained from the matrix."""
    forms, k = linear_forms(matrix.rows, matrix.columns)
    parameters = [1 << j for j, f in enumerate(forms) if f == 1 << j]
    assert len(parameters) == k
    generators = [
        sum(int(bool(f & x)) << j for j, f in enumerate(forms)) for x in parameters
    ]
    for g in generators:
        assert all(sum((g >> j) & 1 for j in row) % 2 == 0 for row in matrix.rows)
    word = 0
    count = [0] * (matrix.columns + 1)
    count[0] = 1
    for i in range(1, 1 << k):
        word ^= generators[(i & -i).bit_length() - 1]
        count[word.bit_count()] += 1
    assert sum(count) == 1 << k and count[0] == 1 and not any(count[1::2])
    return count


def sign(coefficients, t):
    """Sign of the even polynomial at a rational argument."""
    x, y = t.numerator**2, t.denominator**2
    total, power = 0, 1
    for a in reversed(coefficients):
        total = power * a + total * x
        power *= y
    return (total > 0) - (total < 0)


def graeffe(c):
    """If P(x)=E(x²)+x O(x²), return E(x)^2-x O(x)^2."""
    out = [0] * len(c)
    for i, a in enumerate(c):
        if not a:
            continue
        for j in range(i % 2, i + 1, 2):
            out[(i + j) // 2] += (-1 if i % 2 else 1) * (1 if i == j else 2) * a * c[j]
    return out


def one(c, r, maxsteps=10):
    """Count one root inside radius r by strict linear-term dominance."""
    for step in range(maxsteps + 1):
        a, b = r.numerator, r.denominator
        total, p = 0, 1
        for v in reversed(c):
            total = total * a + p * abs(v)
            p *= b
        pivot = abs(c[1]) * a * (p // (b * b))
        if pivot * 2 > total:
            return step
        r *= r
        c = graeffe(c)
    raise ValueError("could not certify by root squaring")


def tree_ratio(plan, matrix, t):
    """Contract the first physical tree with its actual local rows."""
    n = plan.tree.size
    rows = matrix.rows[plan.core_checks : plan.core_checks + plan.tree.checks]
    reduced = [[j - plan.core_bits for j in row] for row in rows]
    first, second = tree_message(
        reduced, n, t, width=3, ports=1, odd_degree=plan.arms + 1
    )
    assert first > 0 and -second > 0
    return -second, first


def offset(a, t, k, round_up):
    """Enclose (a-1/a)/(2t^k) in millionths with integer rounding."""
    x, y = a
    num = 10**6 * (x * x - y * y) * t.denominator**k
    den = 2 * x * y * t.numerator**k
    return -(-num // den) if round_up else num // den


def positive_root(coeff, radius, precision):
    """Bisect a unique positive root without a predicted count or tree data.

    Use directed integer Horner bounds. Ambiguous signs have a rational
    fallback. Verify the final endpoints without interval arithmetic.
    """
    scale = 1 << precision
    low, high = 0, radius.numerator * scale // radius.denominator
    assert sign(coeff, F(high, scale)) < 0
    grid = 1 << (precision + 64)
    scaled = [v * grid for v in reversed(coeff)]
    while high - low > 1:
        mid = (low + high) // 2
        x = mid * mid
        lo = hi = 0
        for term in scaled:
            lo = term + ((lo * x) >> (2 * precision))
            hi = term - ((-hi * x) >> (2 * precision))
        s = 1 if lo > 0 else -1 if hi < 0 else sign(coeff, F(mid, scale))
        if s == 0:
            return F(mid, scale), F(mid, scale)
        if s > 0:
            low = mid
        else:
            high = mid
    a, b = F(low, scale), F(high, scale)
    assert sign(coeff, a) > 0 and sign(coeff, b) < 0
    return a, b


def read_count(plan, matrix, interval):
    # Allow every possible oracle answer with absolute error 2^-m.
    error = F(1, 1 << matrix.columns)
    start, end = interval
    left, right = start - error, end + error
    a, b = tree_ratio(plan, matrix, left), tree_ratio(plan, matrix, right)
    assert a[0] * b[1] < a[1] * b[0]
    low = min(offset(a, t, plan.exponent, False) for t in (left, right))
    high = max(offset(b, t, plan.exponent, True) for t in (left, right))
    decoded = (low + 500000) // 1000000
    assert -500000 < low - 10**6 * decoded <= high - 10**6 * decoded < 500000
    return decoded, low, high


def certificate(cnf, d, arms, radius):
    plan = Window(cnf_cost(cnf), d, arms)
    matrix = plan.expand()
    assert matrix.degrees() == (3, arms + 1) and sphere(plan.rails) == 1
    weights = histogram(matrix)
    coeff = [(-1) ** i * v for i, v in enumerate(weights[::2])]
    steps = one(coeff, radius**2)
    left, right = positive_root(coeff, radius, matrix.columns + 4)
    assert 0 < left <= right < radius
    # The unique zero of P(sqrt(x)) inside radius^2 lies between
    # left^2 and right^2 by continuity. The two nearest zeros of the
    # ordinary weight enumerator are therefore exactly ±i*rho.
    decoded, low, high = read_count(plan, matrix, (left, right))
    signs = []
    thresholds = sorted({0, 1, min(3, 1 << cnf["variables"])})
    for h in thresholds:
        t = calibrate(plan, h)
        s = sign(coeff, t)
        assert s == (1 if h < decoded else -1)
        signs.append(s)
    bits = matrix.columns + 4
    assert 0 <= right - left <= F(1, 1 << bits)
    return {
        **plan.summary(),
        "words": sum(weights),
        "weight_histogram": {str(i): v for i, v in enumerate(weights) if v},
        "root_squarings": steps,
        "unique_pair_inside_radius": str(radius),
        "root_interval": [str(left), str(right)],
        "width_at_most_two_to_minus": bits,
        "decoder_interval_millionths": [low, high],
        "oracle_error_at_most_two_to_minus": matrix.columns,
        "rounded_count": decoded,
        "thresholds": thresholds,
        "signs": signs,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--generate", action="store_true", help="write new results to stdout"
    )
    args = parser.parse_args()
    if not __debug__:
        parser.error("this check requires assertions")
    cnf = json.loads((ROOT / "examples/gap.json").read_text())
    assert cnf == {"variables": 2, "clauses": [[1, -2], [2]]}
    data = [
        certificate(cnf, d, h, r)
        for d, h, r in ((1, 2, F(55, 100)), (1, 6, F(47, 100)), (2, 2, F(46, 100)))
    ]
    assert all(record["rounded_count"] == 1 for record in data)
    if args.generate:
        print(json.dumps(data, indent=2))
    elif data != json.loads(REFERENCE.read_text()):
        raise AssertionError("the zero checks differ from the archive")
    else:
        for case in data:
            print(
                "Nearest zero certified on",
                case["physical_bits"],
                "bits with",
                case["words"],
                "codewords.",
            )


if __name__ == "__main__":
    main()
