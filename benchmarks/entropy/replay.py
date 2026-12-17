"""Exact finite checks for the entropy and rank calculations.

The archive contains SHA-256 digests of the integer paths and rational tau
values. No floating-point number enters the comparison or the gap proof.
"""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError("Run the certificate checks without -O or PYTHONOPTIMIZE.")


ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from src.entropy.rank_walk import steps  # noqa: E402


def certify(d):
    # The affine lift at Q=4 has length n and 1+h information bits.
    n = 1 << (2 * d)
    h = d * (d + 1)
    final = d + 6
    scale = 1 << 64
    digest = sha256()
    product = 1
    prev = None
    for row in steps(2, d, final):
        t = row.index
        tau = row.tau
        for state, z in sorted(row.paths.items()):
            digest.update(f"{t} {state[0]} {int(state[1])} {z:x}\n".encode())
        digest.update(f"{tau.numerator:x}/{tau.denominator:x}\n".encode())
        orbit = 4**t - int(t > 0 and not t % 2)
        assert 0 <= tau and orbit * tau <= n - 1
        if prev is not None:
            assert 3 * tau <= prev
        prev = tau
        if t < final:
            product *= (
                scale + (scale * tau.numerator + tau.denominator - 1) // tau.denominator
            )
    assert row.missing == 0
    # Remaining product <= exp(3 tau/2) <= 1 / (1 - 3 tau/2).
    # Multiply the excess by 12 in bits and compare to 5.
    rest = 1 - 3 * prev / 2
    assert rest > 0
    num = product * rest.denominator
    den = (1 << h) * scale**final * rest.numerator
    assert den <= num and num**12 < (den**12 << 5)
    return dict(
        d=d, exponent=2 * d, dimension=1 + h, last_step=final, digest=digest.hexdigest()
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--print", action="store_true", dest="show")
    args = parser.parse_args()
    cases = [certify(d) for d in range(1, 65)]
    if args.show:
        print(json.dumps(cases, indent=2))
    else:
        saved = Path(__file__).parent / "reference" / "affine.json"
        if json.loads(saved.read_text()) != cases:
            raise SystemExit("finite entropy replay differs from saved record")
        print(
            f"Verified the 5/12-bit inequality at {len(cases)} dimensions through length 2^128."
        )


if __name__ == "__main__":
    main()
