"""Relative approximation or a single unbiased product for real and complex W.

Extra JSON syntax for a complex activity is [real, imaginary]. All components
are rational. Output decimals are for reading. A single product also includes
its exact value as ratios of hexadecimal integers.
"""

import argparse
import json
import math
import random
import secrets
import sys
from collections import Counter
from dataclasses import dataclass
from decimal import Decimal, localcontext, MAX_EMAX, MIN_EMIN
from fractions import Fraction as F
from pathlib import Path

from certify import System, rational
from draw import Choice, Deletion, Work, coin, reduce_checks


@dataclass(frozen=True)
class Gaussian:
    real: F
    imag: F = F(0)

    def __bool__(self):
        return bool(self.real or self.imag)

    def __neg__(self):
        return Gaussian(-self.real, -self.imag)

    def __add__(self, other):
        return Gaussian(self.real + other.real, self.imag + other.imag)

    __radd__ = __add__

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return other + (-self)

    def __mul__(self, other):
        return Gaussian(
            self.real * other.real - self.imag * other.imag,
            self.real * other.imag + self.imag * other.real,
        )

    __rmul__ = __mul__

    def __truediv__(self, scalar):
        return Gaussian(self.real / scalar, self.imag / scalar)

    def squared(self):
        return self.real**2 + self.imag**2


def norm_ceiling(w, bits):
    """Preserve rational moduli exactly, including on saturated rows."""
    r = w.squared()
    a, b = math.isqrt(r.numerator), math.isqrt(r.denominator)
    if a**2 == r.numerator and b**2 == r.denominator:
        return F(a, b)
    grid = 1 << bits
    return F(math.isqrt(r.numerator * grid**2 // r.denominator) + 1, grid)


def rounded(x, grid, rng):
    """Unbiased rounding of a signed rational to a multiple of 1/grid."""
    lower, rem = divmod(x.numerator * grid, x.denominator)
    up = rem > 0 and rng.randrange(x.denominator) < rem
    return F(lower + up, grid)


class ComplexDeletion(Deletion):
    def multiply(self, value, phase, degree, rng):
        # The total Euclidean error is at most
        # sqrt(2)/2 * sum_{d>=1} 1/(d+1)^2 < 1 on every path.
        product = value * phase
        grid = 2 * (degree + 1) ** 2
        return Gaussian(
            rounded(product.real, grid, rng), rounded(product.imag, grid, rng)
        )


def build_model(data, envelope_bits=256):
    if not isinstance(data, dict) or set(data) != {"rows", "activities"}:
        raise ValueError("input requires exactly rows and activities")
    if not isinstance(data["activities"], list) or envelope_bits <= 0:
        raise ValueError("expected an activity list and a positive envelope precision")
    weights = []
    for x in data["activities"]:
        if isinstance(x, list):
            if len(x) != 2:
                raise ValueError("a complex activity must have two components")
            weights.append(Gaussian(rational(x[0]), rational(x[1])))
        else:
            weights.append(Gaussian(rational(x)))
    is_complex = any(w.imag for w in weights)
    radii = [norm_ceiling(w, envelope_bits) for w in weights]
    system = System.from_json({"rows": data["rows"], "activities": radii})
    if any(w.squared() >= 1 for w in weights):
        raise ValueError("each activity must have modulus strictly less than one")
    if not system.admissible(F(1)):
        if not is_complex:
            raise ValueError("the activities fail the trimmed angular test")
        # Work on the core at the requested point. Scaling before contracting
        # can move a free factor that is arbitrarily close to zero.
        rows, core, factor = reduce_checks(system.rows, weights)
        if not core:
            result = ComplexDeletion([], [], radii=[])
            result.factor = factor
            return result
        return RadialModel(rows, core, factor)
    if is_complex:
        return ComplexDeletion(system.rows, weights, radii=radii)
    return Deletion(system.rows, [w.real for w in weights])


@dataclass
class RadialModel:
    """A fixed core before selecting rational interpolation points."""

    rows: list
    weights: list
    factor: Gaussian | F


def lagrange_weights(m, h):
    """Absolute weights at t=1 for t_i=1-(1+h*i^2)/D. Sign is (-1)^i."""
    common = math.prod(1 + h * i**2 for i in range(1, m + 1))
    denominator = h**m * math.factorial(2 * m)
    choose = math.comb(2 * m, m)
    yield F(common * choose, denominator)
    for i in range(1, m + 1):
        choose = choose * (m + 1 - i) // (m + i)
        yield F(2 * (common // (1 + h * i**2)) * choose, denominator)


class Interpolation:
    """Unbiased evaluation using only rational upper radii at inner points."""

    def __init__(self, core, h):
        if h < 64:
            raise ValueError("the interpolation parameter must be at least 64")
        self.core, self.h = core, h
        m = len(core.weights)
        self.denominator = h * m * (1 + h * m**2)
        # The mesh is smaller than |z_j| / D. Thus the rational radius
        # is at most |z_j| and covers every t_i z_j, even at equality.
        self.radii = []
        for w in core.weights:
            lower = max(abs(w.real), abs(w.imag))
            bits = math.ceil(self.denominator / lower).bit_length()
            grid = 1 << bits
            square = w.squared()
            bound = math.isqrt(square.numerator * grid**2 // square.denominator)
            self.radii.append(F(bound, grid))
        system = System.from_json({"rows": core.rows, "activities": self.radii})
        if not system.admissible(F(1)):
            raise ValueError("the inner rational radii fail the trimmed angular test")
        self.selector = Choice((p, i) for i, p in enumerate(lagrange_weights(m, h)))
        self.base = self.point(0)

    def scale(self, i):
        return 1 - F(1 + self.h * i**2, self.denominator)

    def point(self, i):
        t = self.scale(i)
        weights = [w * t for w in self.core.weights]
        if any(w.squared() > r**2 for w, r in zip(weights, self.radii)):
            raise ArithmeticError("the interpolation envelope is too small")
        return ComplexDeletion(self.core.rows, weights, radii=self.radii)

    def sample(self, rate, rng, work):
        i = self.selector.draw(rng)
        model = self.base if i == 0 else self.point(i)
        signed = -self.selector.mass if i % 2 else self.selector.mass
        return self.core.factor * signed * product(model, rate, rng, work)


def poisson_one(rng):
    """Propose k with probability 2^(-k-1) and accept with 2^(k-1)/k!."""
    while True:
        k = 0
        while rng.randrange(2):
            k += 1
        if coin(rng, F(1 << k, 2 * math.factorial(k))):
            return k


def balanced_product(factors):
    """Pair factors of similar bit lengths before forming the final product."""
    layer = list(factors)
    while len(layer) > 1:
        layer = [
            layer[i] * layer[i + 1] if i + 1 < len(layer) else layer[i]
            for i in range(0, len(layer), 2)
        ]
    return layer[0] if layer else F(1)


def product(model, rate, rng, work):
    """One exact, unbiased Poisson product. Its expectation is W."""
    if not rate:
        if model.scale or model.constant:
            raise ValueError("a nonconstant model requires a positive rate")
        return model.factor
    length = sum(poisson_one(rng) for _ in range(rate))
    if isinstance(model, ComplexDeletion):

        def factors():
            for _ in range(length):
                x = model.constant + model.scale * model.trial(rng, work)
                yield 1 + x / rate

        return model.factor * balanced_product(factors())
    # Real arithmetic has just three possible factors.
    counts = Counter(model.trial(rng, work) for _ in range(length))
    return model.factor * math.prod(
        (1 + (model.constant + model.scale * sign) / rate) ** count
        for sign, count in counts.items()
    )


def variance_target(epsilon, single, complex_mode):
    # Reserve 10% of the relative tolerance for decimal rendering.
    if single:
        return F(1)
    target = epsilon * F(9, 10)
    return target**2 / (8 if complex_mode else 4)


def parameters(model, epsilon, failure, single, *, interpolate=False):
    if not 0 < epsilon < 1 or not 0 < failure < 1:
        raise ValueError("epsilon and failure must be strictly between zero and one")
    complex_mode = isinstance(model, ComplexDeletion)
    bound = abs(model.constant.real) + abs(model.constant.imag)
    bound += model.scale * (2 if complex_mode else 1)
    if not bound:
        return 0, 1
    variance = variance_target(epsilon, single, complex_mode)
    rate = math.ceil((2 if interpolate else 1) * bound**2 * (1 + 1 / variance))
    if single:
        return rate, 1
    bits = (math.ceil(1 / failure) - 1).bit_length()
    repeats = math.ceil(F(28 * bits, 5))
    return rate, repeats | 1


def decimal_value(value, epsilon):
    with localcontext() as ctx:
        # Componentwise relative error <= 10^(1-prec) <= epsilon/100.
        ctx.prec = max(17, 4 + len(str(epsilon.denominator)))
        ctx.Emax, ctx.Emin = MAX_EMAX, MIN_EMIN
        return str(Decimal(value.numerator) / Decimal(value.denominator))


def exact_ratio(x):
    return [hex(x.numerator), hex(x.denominator)]


def count(model, rng, *, epsilon=F(1, 5), failure=F(1, 20), single=False, plan=False):
    interpolation = None
    if isinstance(model, RadialModel):
        if not 0 < epsilon < 1:
            raise ValueError("epsilon must be strictly between zero and one")
        variance = variance_target(epsilon, single, True)
        h = math.ceil(64 * (1 + 1 / variance))
        interpolation = Interpolation(model, h)
        model = interpolation.base
    rate, repeats = parameters(
        model, epsilon, failure, single, interpolate=interpolation is not None
    )
    result = {
        "status": "plan",
        "core_columns": len(model.columns),
        "core_rows": len(model.rows),
        "complex": isinstance(model, ComplexDeletion),
        "poisson_rate": rate,
        "products": repeats,
        "expected_draws": rate * repeats,
    }
    if interpolation is not None:
        result["interpolation"] = {
            "points": len(model.columns) + 1,
            "h": interpolation.h,
            "largest_scale": str(interpolation.scale(0)),
        }
    if single:
        result["relative_variance_upper"] = int(bool(rate))
    else:
        result["relative_error"] = str(epsilon)
        result["failure_if_independent"] = str(failure if rate else 0)
    if plan:
        return result

    work = Work()
    if interpolation is None:
        products = [product(model, rate, rng, work) for _ in range(repeats)]
    else:
        products = [interpolation.sample(rate, rng, work) for _ in range(repeats)]
    real = sorted(w.real for w in products)[repeats // 2]
    imag = sorted(w.imag for w in products)[repeats // 2]
    result.update(
        status="statistical" if rate else "deterministic",
        estimate=[decimal_value(x, epsilon) for x in (real, imag)],
        work=vars(work),
    )
    if single or not rate:
        result["exact_product_hex"] = [exact_ratio(x) for x in (real, imag)]
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", help="JSON file or - for stdin")
    parser.add_argument("--epsilon", help="relative error (default 1/5)")
    parser.add_argument("--failure", help="failure bound (default 1/20)")
    parser.add_argument("--single", action="store_true", help="one unbiased product")
    parser.add_argument("--plan", action="store_true", help="estimate cost only")
    parser.add_argument("--seed", type=int, help="reproducible diagnostics only")
    parser.add_argument(
        "--envelope-bits",
        type=int,
        default=256,
        help="precision of the first modulus test before rational interpolation",
    )
    args = parser.parse_args()
    try:
        if args.single and (args.epsilon is not None or args.failure is not None):
            raise ValueError("a single product has a variance bound only")
        raw = sys.stdin.read() if args.input == "-" else Path(args.input).read_text()
        model = build_model(json.loads(raw, parse_float=Decimal), args.envelope_bits)
        rng = secrets.SystemRandom() if args.seed is None else random.Random(args.seed)
        result = count(
            model,
            rng,
            epsilon=rational(args.epsilon if args.epsilon is not None else "1/5"),
            failure=rational(args.failure if args.failure is not None else "1/20"),
            single=args.single,
            plan=args.plan,
        )
        if result["status"] == "statistical":
            if args.seed is None:
                result["randomness"] = "system"
            else:
                result.update(status="diagnostic", randomness="seeded", seed=args.seed)
        print(json.dumps(result, indent=2))
    except (ValueError, ArithmeticError, OSError) as exc:
        print(json.dumps({"status": "inconclusive", "reason": str(exc)}))
        return 2
    return 0


if __name__ == "__main__":
    sys.exit(main())
