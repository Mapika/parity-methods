"""Reversible binary row changes and log certificates on the seven archived inputs."""

import argparse
import csv
import hashlib
import io
import json
import math
import sys
from collections import Counter, defaultdict
from fractions import Fraction
from pathlib import Path

from cubic import cubic
from makecase import encode, make

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "src/deletion"))
from certify import System, active_derivative, tail  # noqa: E402

REFERENCE = Path(__file__).parent / "reference"


def rebase(rows):
    counts = Counter(i for row in rows for i in row)
    hubs = {i for i, d in counts.items() if d > 64}
    groups = defaultdict(list)
    for index, row in enumerate(rows):
        groups[frozenset(hubs.intersection(row))].append(index)
    out = [None] * len(rows)
    for indices in groups.values():
        prev = set()
        for i in indices:
            cur = set(rows[i])
            out[i] = sorted(cur ^ prev)
            prev = cur
        restored = set()
        for i in indices:
            restored.symmetric_difference_update(out[i])
            assert restored == set(rows[i])
    assert min(map(len, out)) > 0
    return out, len(hubs), len(groups)


def degree(rows):
    return max(map(len, rows)), max(Counter(i for row in rows for i in row).values())


def order(m, q, eps):
    k = 0
    while m * q ** (k + 1) > eps * (k + 1) * (1 - q):
        k += 1
    return k


def audit(rerun):
    for family, filename, label, q in [
        ("A", "asymmetric", "active", Fraction(48, 1000)),
        ("B", "cubic", "cubic", Fraction(60, 1000)),
    ]:
        with (REFERENCE / f"{filename}.csv").open() as source:
            for a in csv.DictReader(source):
                if a.get("algorithm", "active") != "active":
                    continue
                n = int(a["n"])
                rows, w, _ = make(n, 5, 781 + n) if family == "A" else cubic(n, 3)
                original = hashlib.sha256(encode(rows, w, 8).encode()).hexdigest()
                assert original == a["sha256"]
                other, hubs, groups = rebase(rows)
                r, c = degree(rows)
                u, v = degree(other)
                assert c == int(a["c"])
                # Compare with 0.46 / (width * sqrt(degree)) using integers only.
                assert (100 * r * min(w)) ** 2 * c > (46 * 10**8) ** 2
                assert (100 * u * max(w)) ** 2 * v < (46 * 10**8) ** 2
                old = json.loads((REFERENCE / f"{label}-{n}.json").read_text())
                original_error = Fraction(old["radius"])
                assert original_error == tail(len(w), q, 8)
                if rerun and n == 1024:
                    assert (
                        active_derivative(other, w, 8, timeout=None)
                        == old["coefficients"]
                    )
                # Bracket the required order for the transformed comparison formula.
                q2 = Fraction((100 * u * max(w)) ** 2 * v, (46 * 10**8) ** 2)
                lo = math.isqrt(q2.numerator * 10**6 // q2.denominator)
                low, high = Fraction(lo, 1000), Fraction(lo + 1, 1000)
                assert low**2 <= q2 < high**2
                k = order(len(w), high, original_error)
                assert order(len(w), low, original_error) == k
                activity, packed = System(rows, w, 10**8).budgets(q)
                assert 0 < packed <= activity < len(w)
                new_error = tail(packed, q, 8)
                yield dict(
                    family=family,
                    n=n,
                    variables=len(w),
                    hubs=hubs,
                    groups=groups,
                    original_width=r,
                    original_degree=c,
                    rebased_width=u,
                    rebased_degree=v,
                    comparison_order_after=k,
                    q=str(q),
                    activity_budget=str(activity),
                    packing_budget_upper=str(packed),
                    original_error=str(original_error),
                    packing_error=str(new_error),
                    sha256=original,
                    rebased_sha256=hashlib.sha256(
                        encode(other, w, 8).encode()
                    ).hexdigest(),
                )


def main():
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--replay", action="store_true", help="run deletion on both small rewrites"
    )
    parser.add_argument(
        "--report", action="store_true", help="write the generated CSV to stdout"
    )
    args = parser.parse_args()
    records = list(audit(args.replay))
    assert len(records) == 7
    buf = io.StringIO()
    writer = csv.DictWriter(buf, fieldnames=records[0].keys(), lineterminator="\n")
    writer.writeheader()
    writer.writerows(records)
    if args.report:
        print(buf.getvalue(), end="")
        return
    assert buf.getvalue() == (REFERENCE / "comparison.csv").read_text()
    for rec in records:
        improvement = Fraction(rec["original_error"]) / Fraction(rec["packing_error"])
        print(
            rec["family"],
            rec["variables"],
            "variables, degree / packed bound",
            f"{float(improvement):.3f}",
        )
    if args.replay:
        print("Both small rewrites reproduce all eight derivative coefficients.")


if __name__ == "__main__":
    main()
