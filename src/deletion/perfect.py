"""Perfect spin and weighted binary-code samplers under a fair-bit model.

The walk uses unbiased estimates of *log* odds, including the contribution
from free factors. It never evaluates exp, log or a floating probability.
"""

from fractions import Fraction as F
import math

from draw import Choice, Deletion, bits, coin


def binary_parts(value):
    """Write a positive rational as 2**k times a rational in [1,2)."""
    if value <= 0:
        raise ValueError("the logarithm needs a positive rational")
    k = value.numerator.bit_length() - value.denominator.bit_length()
    unit = value / F(2) ** k
    if unit < 1:
        unit *= 2
        k -= 1
    return k, unit


def log_coin(rng, unit):
    """A coin of bias log(unit) for 1 <= unit <= 2."""
    if not 1 <= unit <= 2:
        raise ValueError("log coin outside [1,2]")
    probability = 2 * (1 - 1 / unit)
    degree = 1
    while rng.randrange(2):
        degree += 1
    return rng.randrange(degree) == 0 and all(
        coin(rng, probability) for _ in range(degree)
    )


def exp_minus(rng, toss):
    """Given an independent x-coin, return an exp(-x)-coin.

    The chance of making at least k continuations is x**k/k!. An even
    number of continuations therefore has probability exp(-x).
    """
    k = 1
    while rng.randrange(k) == 0 and toss():
        k += 1
    return k % 2 == 1


class LogOdds:
    """Conditional spin decision by an exponential race and gambler's ruin."""

    def __init__(self, plus, minus):
        self.plus, self.minus = plus, minus
        self.ratio = plus.factor / minus.factor
        exponent, self.unit = binary_parts(self.ratio)
        constant = plus.constant - minus.constant
        self.constant_sign = 1 if constant > 0 else -1
        self.exponent_sign = 1 if exponent > 0 else -1
        pieces = [
            (plus.scale, "plus"),
            (minus.scale, "minus"),
            (abs(constant), "known"),
            (abs(exponent), "exponent"),
            (int(self.unit > 1), "unit"),
        ]
        self.radius = math.ceil(sum(p for p, _ in pieces))
        self.terms = Choice(pieces, total=self.radius)

    def signal(self, rng, work):
        """Signed unit signal with mean log(W_plus/W_minus) / radius."""
        term = self.terms.draw(rng)
        if term == "plus":
            return self.plus.trial(rng, work)
        if term == "minus":
            return -self.minus.trial(rng, work)
        if term == "known":
            return self.constant_sign
        if term == "exponent":
            return self.exponent_sign * log_coin(rng, F(2))
        if term == "unit":
            return int(log_coin(rng, self.unit))
        return 0

    def spin(self, rng, work):
        if not (self.plus.scale or self.minus.scale):
            return 1 if coin(rng, self.ratio / (1 + self.ratio)) else -1
        position = 0
        while abs(position) < self.radius:
            direction = 1 if rng.randrange(2) else -1

            def toss():
                value = self.signal(rng, work)
                return value == -direction if value else bool(rng.randrange(2))

            if exp_minus(rng, toss):
                work.steps += 1
                position += direction
        return 1 if position > 0 else -1


class SpinSampler:
    """Pin one original row spin at a time, keeping the input order."""

    def __init__(self, rows, weights):
        self.rows = rows
        self.weights = weights
        self.masks = [sum(1 << j for j in row) for row in rows]
        self.cache = {}

    def spin_sample(self, rng, work):
        flipped = 0
        result = []
        for i, mask in enumerate(self.masks):
            if not mask:
                result.append(1 if rng.randrange(2) else -1)
                continue
            key = i, flipped
            if key not in self.cache:

                def pinned(changed):
                    return Deletion(
                        self.rows[i + 1 :],
                        [
                            -w if changed >> j & 1 else w
                            for j, w in enumerate(self.weights)
                        ],
                    )

                odds = LogOdds(pinned(flipped), pinned(flipped ^ mask))
                if len(self.cache) >= 64:
                    self.cache.clear()
                self.cache[key] = odds
            sign = self.cache[key].spin(rng, work)
            if sign < 0:
                flipped ^= mask
            result.append(sign)
        return result, flipped

    def word_sample(self, rng, work):
        """Thin satisfied factors, then sample the restricted binary kernel."""
        if any(w < 0 for w in self.weights):
            raise ValueError("word probabilities require nonnegative activities")
        _, flipped = self.spin_sample(rng, work)
        allowed = 0
        for j, weight in enumerate(self.weights):
            if not (flipped >> j & 1) and coin(rng, 2 * weight / (1 + weight)):
                allowed |= 1 << j
        word = uniform_kernel(rng, self.masks, allowed)
        return list(bits(word))


def uniform_kernel(rng, masks, allowed):
    """Give the non-pivots fair bits and solve the pivot equations over GF(2)."""
    pivots = {}
    for mask in masks:
        row = mask & allowed
        while row:
            pivot = row.bit_length() - 1
            if pivot not in pivots:
                pivots[pivot] = row
                break
            row ^= pivots[pivot]
    word = rng.randrange(1 << allowed.bit_length()) & allowed
    for pivot, row in sorted(pivots.items()):
        if (row & word).bit_count() % 2:
            word ^= 1 << pivot
    return word
