"""Effective weights for binary parity checks at a single activity i*t.

For t < 1 angles are implicit and all tangent additions stay below a
pole. For t > 1 a pair of long chains supplies attenuation.
"""

from collections import Counter
from dataclasses import dataclass
from fractions import Fraction as F
from functools import cached_property, lru_cache


def add(x, y):
    if x * y >= 1:
        raise ArithmeticError("the next angle reaches or crosses a pole")
    return (x + y) / (1 - x * y)


@dataclass(frozen=True, eq=False)
class Bit:
    """An odd chain, or one variable with two attached checks."""

    length: int = 1
    arms: tuple = ()

    @cached_property
    def size(self):
        return self.length + sum(child.size for arm in self.arms for child in arm)

    @cached_property
    def checks(self):
        return (
            self.length
            - 1
            + sum(1 + sum(child.checks for child in arm) for arm in self.arms)
        )

    def emit(self, matrix):
        root = matrix.reserve(self.length)
        matrix.link(root, self.length)
        for arm in self.arms:
            attach(matrix, root, arm)
        return root


def attach(matrix, root, arm):
    matrix.rows.append([root] + [child.emit(matrix) for child in arm])


class Matrix:
    def __init__(self):
        self.columns = 0
        self.rows = []

    def reserve(self, count):
        start = self.columns
        self.columns += count
        return start

    def link(self, start, length):
        self.rows.extend([j, j + 1] for j in range(start, start + length - 1))

    def degrees(self):
        counts = Counter(j for row in self.rows for j in row)
        return max(map(len, self.rows), default=0), max(counts.values(), default=0)


@dataclass(frozen=True)
class Amplifier:
    t: F
    p: int
    rounds: int
    ratio: F
    arm: tuple

    @cached_property
    def gain(self):
        return self.ratio * self.t

    @cached_property
    def size(self):
        return 1 + sum(bit.size for bit in self.arm)


def pair_size(t, d):
    x = t ** (4 * d + 1)
    return 2 * x / (x * x - 1)


def amplify(t, width):
    """Return a fixed attachment that compensates the bare path weight."""
    t = F(t)
    if t <= 0 or t == 1 or width < 3:
        raise ValueError("use positive t other than 1 and width at least three")
    if t > 1:
        d = 0
        while 2 * t**3 * pair_size(t, d) >= 1:
            d += 1
        return Amplifier(t, 2, d, pair_size(t, d), (Bit(4 * d + 1),) * 2)
    p, u, leaf = 1, t, Bit()
    while u <= 1:
        if p >= width - 1:
            raise ValueError("t must be strictly above the width threshold")
        u = add(u, t)
        p += 1
    first = (leaf,) * p
    if t * u > 1:
        return Amplifier(t, p, 0, u, first)

    # A negative imaginary message -i*b, then a negative check -i*V.
    b = t * u**2
    negative = Bit(arms=(first, first))
    v, copies = b, 1
    while v < 1:
        v = add(v, b)
        copies += 1
    if copies > p:
        raise ArithmeticError("negative arm exceeds the row budget")
    fixed = (negative,) * copies

    # Keep one negative arm fixed. The other gives a strictly growing
    # positive imaginary message. Stop before taking a tangent across a pole.
    current, a, rounds = leaf, t, 0
    while True:
        k, x = 1, a
        while k < p and x * a < 1:
            x = add(x, a)
            k += 1
        children = (current,) * k
        if t * x > 1:
            return Amplifier(t, p, rounds, x, children)
        if k < p:
            break
        new = t * v * x
        if new <= a:
            raise ArithmeticError("the amplifier failed to grow")
        current, a, rounds = Bit(arms=(children, fixed)), new, rounds + 1

    # At most p-k extra leaves suffice. If an ordinary leaf would give
    # exactly pi/2, replace it by the smaller angle of an odd chain.
    while t * x <= 1:
        if len(children) >= p:
            raise ArithmeticError("not enough places to complete the angle")
        d = 5 if t * x == 1 else 1
        children += (Bit(d),)
        x = add(x, t**d)
    return Amplifier(t, p, rounds, x, children)


@lru_cache(maxsize=256)
def correction(t, d):
    """Ratio of an improved leaf to one ordinary leaf."""
    if t > 1:
        w = pair_size(t, d)
        return (1 + t * w) / (1 - t**3 * w)
    x = t ** (4 * d)
    return (1 + x) / (1 - t**2 * x)


def decoration(t, d):
    if t < 1:
        return Bit(4 * d + 1)
    return Bit(arms=((Bit(),), (Bit(4 * d + 1),) * 2))


@dataclass(frozen=True)
class Chain:
    """Equal backbone bits. The first bare positions are the external ports."""

    amp: Amplifier
    bare: int
    strong: int
    slots: int
    upgrades: tuple

    @cached_property
    def effective(self):
        """Exact terminal weight. Bit lengths can scale with the expanded matrix."""
        t = self.amp.t
        negative = self.strong if t < 1 else 0
        sign = (-1) ** (self.bare // 2 + negative + self.slots)
        x = sign * t ** (self.bare + 2 * self.slots) * self.amp.gain**self.strong
        for d in self.upgrades:
            x *= correction(t, d)
        return x

    @cached_property
    def size(self):
        return (
            self.bare
            + self.strong * self.amp.size
            + 2 * self.slots
            + sum(decoration(self.amp.t, d).size for d in self.upgrades)
        )

    @cached_property
    def backbone(self):
        return self.bare + self.strong + self.slots

    @cached_property
    def checks(self):
        high = 1 + sum(child.checks for child in self.amp.arm)
        return (
            self.backbone
            - 1
            + self.strong * high
            + self.slots
            + sum(decoration(self.amp.t, d).checks for d in self.upgrades)
        )

    def emit(self, matrix):
        root = matrix.reserve(self.backbone)
        matrix.link(root, self.backbone)
        for j in range(self.strong):
            attach(matrix, root + self.bare + j, self.amp.arm)
        for j in range(self.slots):
            arm = (Bit(),)
            if j < len(self.upgrades):
                arm += (decoration(self.amp.t, self.upgrades[j]),)
            attach(matrix, root + self.bare + self.strong + j, arm)
        return root


def power_gap(step, gap):
    """For step > 1 and gap >= 1 return k and gap/step^k in [1,step)."""
    powers = []
    x, y = step.numerator, step.denominator
    a, b = gap.numerator, gap.denominator
    while x * b <= y * a:
        powers.append((x, y))
        x, y = x * x, y * y
    k = 0
    for x, y in reversed(powers):
        k *= 2
        if x * b <= y * a:
            a, b = a * y, b * x
            k += 1
    return k, F(a, b)


def synthesize(amp, target, precision, ports=1):
    """Achieve relative error at most 2^-precision without evaluating logarithms.

    For fixed t the slot count grows linearly with precision. Try powers of
    two to avoid hidden constants in the constructive bound.
    """
    if not target or precision < 1 or ports < 0:
        raise ValueError(
            "need a nonzero target, positive precision and nonnegative ports"
        )
    t, gain = amp.t, amp.gain
    if t > 1:
        return synthesize_large(amp, F(target), precision, ports)
    bare = 2 * max(1, (ports + 1) // 2)
    while t**bare * gain > abs(target):
        bare += 2
    slots = 0
    # A huge tree may have an exact ratio with millions of bits. Use
    # a dyadic upper bound, with verified slack for its accumulated error.
    # This never changes the rational activity in the emitted graph.
    scale = 1 << (precision + 12)
    while True:
        round_up = gain.denominator.bit_length() > scale.bit_length()
        top = (
            F(-(-gain.numerator * scale // gain.denominator), scale)
            if round_up
            else gain
        )
        step = top * top
        n = ((target < 0) + bare // 2 + slots) % 2
        value = t ** (bare + 2 * slots) * top**n
        if value > abs(target):
            bare += 2
            continue
        extra, gap = power_gap(step, abs(target) / value)
        n += 2 * extra
        if round_up:
            if (n << (precision + 2)) > scale:
                scale = 1 << (precision + 2 + n.bit_length())
                continue
            # Reserve at most a quarter of the error for each of the
            # dyadic roundings. All three losses are in the same direction.
            grid = 1 << (precision + 2)
            gap = F((gap.numerator * grid) // gap.denominator, grid)
        ds, d = [], 0
        while (gap - 1) * (1 << (precision + int(round_up))) > 1 and len(ds) <= slots:
            d += 1
            upgrade = correction(t, d)
            while gap >= upgrade and len(ds) <= slots:
                gap /= upgrade
                ds.append(d)
        if len(ds) <= slots:
            return Chain(amp, bare, n, slots, tuple(ds))
        slots = max(1, 2 * slots)


def synthesize_large(amp, target, precision, ports):
    """For t > 1 attach long arms and corrections in pairs.

    Pairing makes all zero-bit prefactors positive, even though a single
    two-chain arm contributes a negative real factor.
    """
    t, c = amp.t, amp.gain
    slots = 0
    while True:
        bare = 4 * max(1, (ports + 3) // 4) + (2 if target < 0 else 0)
        value = t ** (bare + 2 * slots)
        n = 0
        while value > abs(target):
            value *= c**2
            n += 2
        while value * t**4 <= abs(target):
            value *= t**4
            bare += 4
        gap = abs(target) / value
        ds, d = [], amp.rounds
        while (gap - 1) * (1 << precision) > 1 and len(ds) <= slots:
            d += 1
            upgrade = correction(t, d) ** 2
            while gap >= upgrade and len(ds) <= slots:
                gap /= upgrade
                ds.extend([d, d])
        if len(ds) <= slots:
            return Chain(amp, bare, n, slots, tuple(ds))
        slots = max(2, 2 * slots)


def zero_tree(amp, pairs):
    """A connected incidence tree with value proportional to 1-t^(2b)*gain^n.

    Choose the bare count 2b close to the crossing, keeping b+n odd.
    """
    if pairs < 1:
        raise ValueError("the number of bare pairs must be positive")
    if amp.t > 1:
        # Keep an odd number of bare pairs and even many attenuators.
        pairs |= 1
        n = 0
        weight = amp.t ** (2 * pairs)
        while weight > 1:
            weight *= amp.gain**2
            n += 2
        return Chain(amp, 2 * pairs, n, 0, ())
    n = (pairs + 1) % 2
    weight = amp.t ** (2 * pairs) * amp.gain**n
    while weight < 1:
        weight *= amp.gain**2
        n += 2
    return Chain(amp, 2 * pairs, n, 0, ())
