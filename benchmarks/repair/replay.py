"""Replay the disjoint-repair examples with independent line tests."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import sys

from independent import valid

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from src.repair import packing  # noqa: E402
from src.repair.spectrum import Field, Packing  # noqa: E402

ARCHIVE = Path(__file__).with_name("reference") / "packings.json"
CASES = (
    (2, 5),
    *((3, d) for d in range(1, 7)),
    (4, 4),
    *((5, d) for d in range(1, 5)),
    (7, 2),
    (9, 2),
)


def inspect(g, d, direct=False):
    """Check all helpers in all rows and every possible inverse query."""
    f = Field(g)
    length = f.q**d
    j = length * 7 // 13
    p = Packing(f, d, j)
    engine = "templates" if direct else "geometry"
    fingerprint = sha256()
    used = bytearray(length)
    triples = fives = 0
    size = packing.number(d) if direct else p.size
    for i in range(size):
        row = packing.repair(d, j, i) if direct else p.repair(i)
        if not valid(row, j, g, d, f.polynomial):
            raise ValueError(f"{engine} invalid row at {(g, d, i)}")
        triples += len(row) == 3
        fives += len(row) == 5
        fingerprint.update(bytes([len(row)]))
        for x in row:
            if x == j or not 0 <= x < length or used[x]:
                raise ValueError(f"{engine} helper collision at {(g, d, i, x)}")
            used[x] = 1
            r = packing.lookup(d, j, x) if direct else p.lookup(x)
            if r != i:
                raise ValueError(f"{engine} inverse mismatch at {(g, d, i, x)}")
            fingerprint.update(x.to_bytes(4, "little"))
    for x, flag in enumerate(used):
        if not flag:
            r = packing.lookup(d, j, x) if direct else p.lookup(x)
            if r is not None:
                raise ValueError(f"{engine} unused point returned at {(g, d, x)}")
    n = length - 1
    # Compare directly with the ray and parity obstructions.
    h = n // (f.q - 1)
    t = n // 3 if g % 2 == 0 else h * ((f.q - 5) // 3)
    bound = t + (n - 3 * t) // 5
    if (n - 3 * t) % 5 in (1, 3):
        bound -= 1
    if triples > t or triples + fives != bound:
        raise ValueError(f"{engine} wrong cardinality at {(g, d)}")
    return dict(
        engine=engine,
        g=g,
        d=d,
        modulus=f.polynomial,
        length=length,
        target=j,
        locality_3=t,
        triples=triples,
        fives=fives,
        total=bound,
        unused=n - sum(used),
        sha256=fingerprint.hexdigest(),
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--print", action="store_true", help="emit regenerated JSON to stdout"
    )
    args = parser.parse_args()
    rows = [inspect(g, d) for g, d in CASES] + [
        inspect(3, d, True) for d in range(1, 7)
    ]
    if args.print:
        print(json.dumps(rows, indent=2))
    elif rows != json.loads(ARCHIVE.read_text()):
        raise SystemExit("repair record differs from the checked reference")
    else:
        n = sum(row["total"] for row in rows)
        helpers = sum(row["length"] for row in rows)
        print(
            f"Verified {n:,} repairs and {helpers:,} inverse queries in {len(rows)} packings."
        )


if __name__ == "__main__":
    main()
