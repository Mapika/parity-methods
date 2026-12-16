"""Disjoint XOR repairs for the binary affine-line lift on GF(2^g)^d.

Run with python -m src.repair.spectrum -g 5 -d 2 --index 296.
The general algebraic construction has its own ordering of the repairs.
"""

import argparse
from dataclasses import dataclass
from fractions import Fraction
import json

from .binary import Field, line_count, line_index, partial_line
from .rays import base_group, base_index, grouped
from .packets import packet
from .packing import listed_checks


def counts(g, d):
    """Integer optimum at locality three and at unrestricted locality."""
    if g < 2 or d < 1:
        raise ValueError("use g ≥ 2 and d ≥ 1")
    h = ((1 << (g * d)) - 1) // ((1 << g) - 1)
    short = h * line_count(g)
    return short, short + (4 * h // 5 - (h % 5 in (2, 4)) if g % 2 else 0)


@dataclass(frozen=True)
class Packing:
    field: Field
    d: int
    target: int = 0

    def __post_init__(self):
        if self.d < 1 or not 0 <= self.target < self.length:
            raise ValueError("use positive d and a target below the length")

    @property
    def length(self):
        return 1 << (self.field.g * self.d)

    @property
    def short(self):
        return counts(self.field.g, self.d)[0]

    @property
    def size(self):
        return counts(self.field.g, self.d)[1]

    def _local(self, index):
        f = self.field
        ray, slot = divmod(index, line_count(f.g))
        high = self.length >> f.g
        while ray >= high:
            ray -= high
            high >>= f.g
        return tuple(
            self.target ^ f.vec(c, high + ray) for c in partial_line(f.g, (), slot)
        )

    def _local_index(self, x):
        f = self.field
        q = f.q
        high = ((x.bit_length() - 1) // f.g) * f.g
        a = x >> high
        slot = line_index(f.g, (), a)
        if slot is None:
            return None
        ray = f.vec(f.inv(a), x) - (1 << high)
        ray += (self.length - (q << high)) // (q - 1)
        return ray * line_count(f.g) + slot

    def repair(self, index, local=False):
        """One optimal repair. Use local=True for the separate triples-only family."""
        if not 0 <= index < (self.short if local else self.size):
            raise IndexError("repair index outside the packing")
        f = self.field
        if local or f.g % 2 == 0:
            return self._local(index)
        width = 5 * line_count(f.g) + 4
        shift = 0
        d = self.d
        while d > 4:
            d -= 4
            chunk = grouped(f.q, 4) * width << (f.g * d)
            if index < chunk:
                block, slot = divmod(index, width)
                i, t = divmod(block, 1 << (f.g * d))
                group = base_group(f, 4, i).lift(f, t)
                break
            index -= chunk
            shift += 4 * f.g
        else:
            i = min(index // width, grouped(f.q, d))
            slot = index - i * width
            group = base_group(f, d, i)
        directions = group.directions(f)
        row = packet(f, group.parameters).row(f.g, slot)
        return tuple(self.target ^ (f.vec(c, directions[j]) << shift) for j, c in row)

    def lookup(self, helper, local=False):
        """Return the index containing this coordinate, or None if unused."""
        if not 0 <= helper < self.length:
            raise ValueError("coordinate outside the code")
        x = self.target ^ helper
        if not x:
            return None
        f = self.field
        if local or f.g % 2 == 0:
            return self._local_index(x)
        d = self.d
        width = 5 * line_count(f.g) + 4
        offset = 0
        while d > 4:
            d -= 4
            lo = x & ((1 << (4 * f.g)) - 1)
            x >>= 4 * f.g
            if lo:
                i = base_index(f, 4, lo)
                group = base_group(f, 4, i)
                j, c = group.locate(f, lo)
                if j == 0:
                    value = 1
                else:
                    s = group.parameters[j - 1]
                    value = group.coefficient(f) ^ f.mul(s, s)
                t = f.vec(f.inv(f.mul(c, value)), x)
                block = (i << (f.g * d)) + t
                break
            offset += grouped(f.q, 4) << (f.g * d)
        else:
            block = base_index(f, d, x)
            group = base_group(f, d, block)
            j, c = group.locate(f, x)
        slot = packet(f, group.parameters).index(f.g, j, c)
        return None if slot is None else (offset + block) * width + slot


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bits", "-g", type=int, default=3)
    parser.add_argument("--dimension", "-d", type=int, default=2)
    parser.add_argument("--target", "-j", type=int, default=0)
    parser.add_argument(
        "--modulus", type=lambda x: int(x, 0), help="binary polynomial mask"
    )
    parser.add_argument(
        "--local", action="store_true", help="use a triples-only packing"
    )
    parser.add_argument("--counts", action="store_true", help="skip field construction")
    choices = parser.add_mutually_exclusive_group()
    choices.add_argument("--index", type=int, help="zero-based repair index")
    choices.add_argument("--helper", type=int, help="find a helper in the packing")
    args = parser.parse_args()
    g, d, j = args.bits, args.dimension, args.target
    try:
        short, total = counts(g, d)
        m = 1 << (g * d)
        if not 0 <= j < m:
            raise ValueError("target outside the code")
        out = dict(
            bits=g,
            dimension=d,
            length=m,
            target=j,
            fractional=str(Fraction(m - 1, 3)),
            locality_3=short,
            locality_4=short,
            locality_5=total,
            unrestricted=total,
        )
        if args.counts:
            if (
                args.helper is not None
                or args.index is not None
                or args.modulus is not None
            ):
                parser.error("--counts excludes --modulus, --index and --helper")
        else:
            packing = Packing(Field(g, args.modulus), d, j)
            out.update(modulus=packing.field.polynomial, triples_only=args.local)
            i = args.index
            if args.helper is not None:
                i = packing.lookup(args.helper, args.local)
                out["index"] = i
            if i is not None:
                row = packing.repair(i, args.local)
                out.update(index=i, helpers=row, checks=listed_checks(j, row))
        print(json.dumps(out, indent=2))
    except (ValueError, IndexError) as err:
        parser.error(str(err))


if __name__ == "__main__":
    main()
