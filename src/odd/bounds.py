"""Integer certificates for odd-query linear codes and a two-word converse.

All computations of bounds use integers or fractions. The search only chooses
witnesses. Calling replay on one witness gives an upper bound independently
of how or where the parameters were found. The user supplies a field order.
"""

import argparse
from dataclasses import asdict, dataclass
from fractions import Fraction as F
import json
from math import comb, isqrt, perm


def urn(n: int, r: int, a: int) -> F:
    """Minimum worst error forced by ANY two words at radius a, r odd."""
    if not (1 <= r <= n and r % 2 and 0 <= a <= n):
        raise ValueError("need 1 <= r <= n, r odd, and 0 <= a <= n")
    if 2 * a >= n:
        return F(1, 2)
    return F(
        sum(comb(a, i) * comb(n - a, r - i) for i in range(r // 2 + 1, r + 1)),
        comb(n, r),
    )


def threshold(r: int, bits: int = 72) -> tuple[F, F]:
    """Enclose max (z-z^r)/(1+z) by bracketing the stationary point."""
    if r < 3 or bits < 1:
        raise ValueError("need r >= 3 and positive precision")
    lo, hi = F(0), F(1)
    for _ in range(bits):
        z = (lo + hi) / 2
        if (r + (r - 1) * z) * z ** (r - 1) <= 1:
            lo = z
        else:
            hi = z
    return (lo - lo**r) / (1 + lo), (hi - lo**r) / (1 + lo)


def _ceil(x: F) -> int:
    return -(-x.numerator // x.denominator)


def _ilog(x: int, y: int) -> int:
    """Floor log2(x / y), for positive integers."""
    k = x.bit_length() - y.bit_length()
    if (x << max(-k, 0)) < (y << max(k, 0)):
        k -= 1
    return k


def _log(x: F, *, upper: bool) -> F:
    """Round log2 by an integer comparison on a rational power."""
    p = 128
    a, b = x.numerator**p, x.denominator**p
    return F(-_ilog(b, a) if upper else _ilog(a, b), p)


def _root(x: F) -> F:
    m = 1 << 40
    return (
        F(isqrt((x.numerator * m * m - 1) // x.denominator) + 1, m) if x > 0 else F(0)
    )


def _iroot(m: int, h: int) -> int:
    lo, hi = 1, 1 << ((m.bit_length() + h - 1) // h)
    while hi > lo + 1:
        t = (lo + hi) // 2
        if t**h <= m:
            lo = t
        else:
            hi = t
    return lo


@dataclass(frozen=True)
class Parameters:
    n: int
    q: int
    r: int
    a: int

    def __post_init__(self):
        if not (1 <= self.a < self.n and self.q >= 2 and self.r >= 3 and self.r % 2):
            raise ValueError("need 1 <= a < n, q >= 2, and odd r >= 3")

    @property
    def h(self):
        return self.r // 2

    @property
    def m(self):
        return self.a // self.r + 1

    @property
    def D(self):
        return self.n * (self.q - 1) + self.r * self.m

    @property
    def B(self):
        return F(self.D, self.r * self.m)

    @property
    def cap(self):
        return max(0, self.n - (2 if self.q == 2 else 1) * self.a)

    @property
    def even(self):
        return self.q % 2 == 0


def variance(p: Parameters, length: int) -> F:
    """Overlap cost for two h-subsets of one pool, with random repairs."""
    h = p.h
    if length < h:
        raise ValueError("pool shorter than h")
    return sum(
        F(
            comb(h, j) * comb(length - h, h - j) * p.D**j,
            comb(length, h) * p.m * perm(p.r, j),
        )
        for j in range(1, h + 1)
    )


@dataclass(frozen=True)
class Witness:
    start: int
    pool: int
    rounds: int

    @property
    def time(self) -> int:
        return self.start + self.pool * self.rounds


@dataclass(frozen=True)
class Result:
    radius: int
    dimension: int


def _trajectory(p: Parameters, w: Witness):
    t = w.start
    if not (0 < t <= p.D and w.rounds >= 0):
        raise ValueError("need 1 <= start <= D and nonnegative rounds")
    V = variance(p, w.pool)
    H = F(p.n * (p.q - 1) * t, p.D) * _log(F(2719 * p.D, 1000 * t), upper=True)
    u = F(p.D - 1, t + 1)
    logq = _log(F(p.q), upper=False)
    grid = p.D**2
    for j in range(w.rounds + 1):
        radius = dimension = p.cap
        # The zero shift has an independent posterior bound from the dummies.
        z = (p.B - 1) / (t + 1)
        tv = (_root(u) + _root(min(u, z))) / 2
        if tv < 1:
            cost = F(p.n * (p.q - 1) * t, p.D)
            radius = min(radius, int((4 if p.even else 8) * cost / (1 - tv)))
        increment = _log(1 + u, upper=True)
        if logq > increment:
            dimension = min(dimension, int(H / (logq - increment)))
        yield Result(min(radius, dimension), dimension)
        if j == w.rounds:
            break
        H += w.pool * increment
        factor = 2 * (1 + u)
        if p.even:
            factor = min(factor, 4 * u)
        t += w.pool
        nxt = min(u, F(p.D - 1, t + 1), z + factor * V)
        u = F(_ceil(nxt * grid), grid)


def replay(p: Parameters, w: Witness) -> Result:
    """Bound the dual radius and the dimension in field symbols."""
    for answer in _trajectory(p, w):
        pass
    return answer


def search(p: Parameters) -> dict:
    """Try a short deterministic grid. No claim of optimality."""
    unit = _ceil(F(p.D, p.r * _iroot(p.m, p.h)))
    best = {"radius": p.cap, "dimension": p.cap}
    evidence = {key: None for key in best}
    # Include the elementary distance cap if the pool estimate does not improve it.
    if p.cap:
        for i in (3, 4, 5, 6, 8, 10, 12, 16, 20, 24, 32, 48):
            length = max(p.h, (unit * i + 3) // 4)
            if length >= p.n:
                continue
            for t in {1, unit, max(1, length // 3)}:
                if t > p.D:
                    continue
                it = _trajectory(p, Witness(t, length, 3 * p.D.bit_length() + 10))
                for j, result in enumerate(it):
                    for key in best:
                        bound = getattr(result, key)
                        if bound < best[key]:
                            best[key] = bound
                            evidence[key] = asdict(Witness(t, length, j))
                    if t + j * length > p.D:
                        break
    return {"parameters": asdict(p), "upper": best, "witness": evidence}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int, help="block length")
    parser.add_argument("q", type=int, help="field order (assumed to be a prime power)")
    parser.add_argument("r", type=int, help="odd query budget >= 3")
    parser.add_argument("a", type=int, help="number of adversarial substitutions")
    parser.add_argument(
        "--replay", nargs=3, type=int, metavar=("START", "POOL", "ROUNDS")
    )
    args = parser.parse_args()
    p = Parameters(args.n, args.q, args.r, args.a)
    report = asdict(replay(p, Witness(*args.replay))) if args.replay else search(p)
    if p.r <= p.n:
        report["two_word_error_floor"] = str(urn(p.n, p.r, p.a))
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
