"""Exact tests and outward-rounded intervals for ordinary local correction.

Only the explicit parts of the sufficient conditions are used. A failed
test makes no assertion about what is possible or what the unknown positive
slack would permit. The endpoint delta=0 is used only as a limit in searches.
"""

import argparse
from fractions import Fraction as F
import json
from typing import Callable


def exponent(r: int, bounded_multiplicity: bool = False) -> F:
    """Information exponent. The optional refinement requires linearity."""
    if r < 3:
        raise ValueError("the query bound must be at least three")
    if r % 2:
        return 1 - F(2, r - 1)
    if bounded_multiplicity:
        return 1 - F(2 * r, r * r - 2)
    return 1 - F(2 * (r + 1), (r + 2) * (r - 1))


def delta_factor(r: int, delta: F) -> F:
    """Threshold D_r in signed advantage. Its positive range ends at 1/4."""
    if r < 4 or r % 2 or not (0 <= delta <= 1):
        raise ValueError("need even r >= 4 and 0 <= delta <= 1")
    t = min(2 * F(delta), F(1, 2))
    return (1 - t) ** r - t**r


def meets(r: int, delta: F, eta: F, *, product: bool = False) -> bool:
    """Test the explicit threshold for binary odd or arbitrary even queries.

    eta is twice success minus one. For odd r, product=True restricts the
    decoder to signed products of r distinct preselected signs. At zero
    radius the result is the limiting comparison only.
    """
    if r < 3 or not (0 <= delta <= 1 and 0 <= eta <= 1):
        raise ValueError("need r >= 3, 0 <= delta <= 1 and 0 <= eta <= 1")
    delta, eta = F(delta), F(eta)
    if r % 2 == 0:
        if product:
            raise ValueError("the signed-product option is for odd queries")
        return eta > 0 and eta >= delta_factor(r, delta)
    lam = (1 - 2 * min(delta, F(1, 4))) ** r
    if eta >= lam:
        return True
    if product:
        # At the critical a, 1-2 beta = [r-(r-1)a]/[r+(r-1)a].
        x = F(r, r - 1) * (lam - eta) / (lam + eta)
        return x ** (r - 1) * (r + (r - 1) * x) <= 1
    # Compare after clearing denominators and taking power r-1.
    return (r - 1) ** (r - 1) * (1 + eta) ** r >= r**r * (1 + lam) * (
        1 - eta / lam
    ) ** (r - 1)


def bracket(ok: Callable[[F], bool], upper: F, places: int) -> tuple[F, F] | None:
    """Enclose the first crossing of a monotone test by adjacent decimals."""
    if not 1 <= places <= 30:
        raise ValueError("use between 1 and 30 decimal places")
    if ok(F(0)):
        return F(0), F(0)
    if not ok(upper):
        return None
    scale = 10**places
    low, high = 0, -((-upper * scale) // 1)
    while high - low > 1:
        mid = (low + high) // 2
        if ok(F(mid, scale)):
            high = mid
        else:
            low = mid
    return F(low, scale), F(high, scale)


def radius(r: int, success: F = F(2, 3), *, product: bool = False, places: int = 10):
    """Minimum sufficient corruption fraction at this fixed success level."""
    if not F(1, 2) < success <= 1:
        raise ValueError("success must exceed 1/2 and be at most one")
    return bracket(
        lambda x: meets(r, x, 2 * F(success) - 1, product=product), F(1, 4), places
    )


def success_interval(r: int, delta: F, *, product: bool = False, places: int = 10):
    """Enclose the sufficient success probability at a given noise fraction."""
    return bracket(
        lambda x: x >= F(1, 2) and meets(r, delta, 2 * x - 1, product=product),
        F(1),
        places,
    )


def decimals(values, places: int):
    if values is None:
        return None
    scale = 10**places
    return [f"{v // 1}.{int(v % 1 * scale):0{places}d}" for v in values]


def report(r: int, delta: F, success: F, places: int = 10) -> dict:
    if not 0 < delta <= 1:
        raise ValueError("radius must be positive and at most one")
    if not F(1, 2) < success <= 1:
        raise ValueError("success must exceed 1/2 and be at most one")
    base = exponent(r)
    result = {
        "queries": r,
        "radius": str(delta),
        "success": str(success),
        "alphabet": "binary" if r % 2 else "any fixed finite alphabet",
        "information_exponent": str(base),
        "meaning": "Sufficient asymptotic thresholds only. Use the upper interval endpoint. A zero radius cutoff requires positive radius.",
    }
    for product in [False, True] if r % 2 else [False]:
        key = "signed_product" if product else "adaptive"
        known = meets(r, delta, 2 * success - 1, product=product)
        row = {
            "meets_explicit_condition": known,
            "sufficient_success": decimals(
                success_interval(r, delta, product=product, places=places), places
            ),
            "sufficient_radius": decimals(
                radius(r, success, product=product, places=places), places
            ),
        }
        if known:
            row["certified_exponent"] = str(base)
        if r % 2 == 0 and 2 * success - 1 > delta_factor(r, delta):
            row["strict_improvement"] = True
            row["certified_exponent"] = str(1 - F(2, r - 1))
        if row["sufficient_radius"] is None:
            row["note"] = (
                "The supplied success misses the explicit threshold even at radius 1/4."
            )
        result[key] = row
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("queries", type=int)
    parser.add_argument(
        "--radius", type=F, required=True, help="positive fraction of corrupted symbols"
    )
    parser.add_argument(
        "--success", type=F, default=F(2, 3), help="fraction or decimal (default 2/3)"
    )
    parser.add_argument("--places", type=int, default=10)
    args = parser.parse_args()
    try:
        result = report(args.queries, args.radius, args.success, args.places)
    except ValueError as e:
        parser.error(str(e))
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
