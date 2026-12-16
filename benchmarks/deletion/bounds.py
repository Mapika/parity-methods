"""Reprice the eight archived coefficient lists at fixed and automatically selected q."""

import argparse
import csv
import hashlib
import io
import json
import sys
from fractions import Fraction as F
from pathlib import Path

import affine
from cubic import cubic
from makecase import encode, make

ROOT = Path(__file__).resolve().parents[2]
REFERENCE = Path(__file__).with_name("reference")
sys.path.insert(0, str(ROOT / "src/deletion"))
from certify import System, certificate, passage_tail, sharp_tail, tail  # noqa: E402


def systems():
    with (REFERENCE / "comparison.csv").open() as source:
        for record in csv.DictReader(source):
            family, n = record["family"], int(record["n"])
            rows, weights, _ = make(n, 5, 781 + n) if family == "A" else cubic(n, 3)
            yield family, rows, weights, 8, F(record["q"]), record["sha256"]
    record = json.loads((REFERENCE / "affine-12.json").read_text())
    rows, weights, _ = affine.make()
    yield "C", rows, weights, 12, F(record["q"]), record["input_sha256"]


def report():
    for family, rows, weights, order, q, digest in systems():
        assert (
            hashlib.sha256(encode(rows, weights, order).encode()).hexdigest() == digest
        )
        system = System(rows, weights, 10**8)
        _, groups, peaks = system.passage_profile(q)
        old = tail(len(weights), q, order)
        packed = tail(sum(groups.values()), q, order)
        passage = passage_tail(groups, peaks, q, order)
        sharp = sharp_tail(groups, peaks, q, order)
        # Request an unattainable tolerance to compare at the fixed order.
        info = certificate(system, "1e-100", plan=True, max_order=order)
        assert info["status"] == "inconclusive"
        auto = F(info["bound_at_max_order"])
        assert 0 < auto <= sharp <= passage <= packed < old
        yield dict(
            family=family,
            columns=len(weights),
            order=order,
            q=q,
            degree=old,
            packing=packed,
            passage=passage,
            sharp=sharp,
            chosen_q=info["q"],
            chosen_bound=auto,
            sha256=digest,
        )


def main():
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--report", action="store_true", help="write generated CSV")
    args = parser.parse_args()
    records = list(report())
    assert len(records) == 8
    buf = io.StringIO()
    writer = csv.DictWriter(buf, fieldnames=records[0].keys(), lineterminator="\n")
    writer.writeheader()
    writer.writerows(records)
    if args.report:
        print(buf.getvalue(), end="")
        return
    assert buf.getvalue() == (REFERENCE / "bounds.csv").read_text()
    for r in records:
        print(
            r["family"],
            r["columns"],
            "columns, fixed and chosen q",
            f"{float(r['sharp']):.8g}",
            f"{float(r['chosen_bound']):.8g}",
        )


if __name__ == "__main__":
    main()
