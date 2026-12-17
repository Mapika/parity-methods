"""Small finite fields for the syndrome examples, with no external packages.

Pack polynomial coefficients as little-endian base-p digits. Field discovery
uses trial division and exhaustive irreducibility tests for odd extensions.
Use a known field implementation in applications with large characteristics.
"""

from functools import lru_cache
from math import isqrt

from ..repair.binary import Field


def _digits(a, p, k):
    for _ in range(k):
        a, t = divmod(a, p)
        yield t


def _pack(coeffs, p):
    s = 0
    for v in reversed(coeffs):
        s = p * s + v % p
    return s


def _reduce(v, polynomial, p):
    """Polynomial division by a monic polynomial. Mutates v."""
    g = len(polynomial) - 1
    while len(v) > g:
        c = v.pop()
        start = len(v) - g
        for i in range(g):
            v[start + i] = (v[start + i] - c * polynomial[i]) % p
    return v


def _modulus(p, g):
    for c in range(1, p**g):
        if c % p == 0:
            continue
        f = [*_digits(c, p, g), 1]
        if all(
            any(_reduce(f[:], [*_digits(d, p, t), 1], p))
            for t in range(1, g // 2 + 1)
            for d in range(p**t)
            if d % p
        ):
            return f
    raise ArithmeticError("no irreducible polynomial")


class FiniteField:
    """Valid elements are integers from 0 to q - 1 inclusive."""

    def __init__(self, q, modulus=None):
        if not isinstance(q, int) or q < 2:
            raise ValueError("use a prime power q >= 2")
        p = next((p for p in range(2, isqrt(q) + 1) if q % p == 0), q)
        self.q = q
        self.p = p
        r, g = q, 0
        while r % p == 0:
            r //= p
            g += 1
        if r != 1:
            raise ValueError("field size must be a prime power")
        self.g = g
        self.binary = Field(g, modulus) if p == 2 and g > 1 else None
        if modulus is not None and not self.binary:
            raise ValueError("custom modulus supported only for binary extensions")
        self.modulus = (
            self.binary.polynomial if self.binary else _modulus(p, g) if g > 1 else None
        )

    def validate(self, x):
        if type(x) is not int or not 0 <= x < self.q:
            raise ValueError(f"{x!r} is not a field label for q={self.q}")

    def add(self, a, b):
        if self.p == 2:
            return a ^ b
        if self.g == 1:
            return (a + b) % self.p
        return _pack([x + y for x, y in zip(self.digits(a), self.digits(b))], self.p)

    def neg(self, a):
        if self.p == 2:
            return a
        if self.g == 1:
            return (-a) % self.p
        return _pack([-x for x in self.digits(a)], self.p)

    def digits(self, a):
        return tuple(_digits(a, self.p, self.g))

    @lru_cache(maxsize=16384)
    def mul(self, a, b):
        if self.g == 1:
            return a * b % self.p
        if self.binary:
            return self.binary.mul(a, b)
        v = [0] * (2 * self.g - 1)
        for i, x in enumerate(self.digits(a)):
            for j, y in enumerate(self.digits(b)):
                v[i + j] += x * y
        return _pack(_reduce(v, self.modulus, self.p), self.p)

    def power(self, a, e):
        if e < 0:
            raise ValueError("negative exponent")
        result = 1
        while e:
            if e & 1:
                result = self.mul(a, result)
            a = self.mul(a, a)
            e >>= 1
        return result

    def inv(self, a):
        if not a:
            raise ZeroDivisionError("the zero scalar has no inverse")
        return self.power(a, self.q - 2)

    def scale(self, c, u):
        return tuple(self.mul(c, x) for x in u)

    def plus(self, u, v):
        return tuple(self.add(x, y) for x, y in zip(u, v, strict=True))
