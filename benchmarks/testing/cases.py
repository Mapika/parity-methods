"""Small decoders exercising the extremal cubic and clean-input pruning."""

from itertools import product


def parity(addresses, sign=1):
    if not addresses:
        return sign
    first, *rest = addresses
    return [first, parity(rest, -sign), parity(rest, sign)]


def endpoint():
    """Two equal groups with clean success 3/4 and 1, respectively."""
    low = [["3/4", parity(range(3))], ["1/4", parity(range(3, 6), -1)]]
    high = [[1, parity(range(3, 6))]]
    return {
        "words": [[-1] * 6, [1] * 6],
        "rows": [low] * 3 + [high] * 3,
        "delta": "1/6",
    }


def nonlinear(m=128):
    """Repeat the two signs and their Boolean AND, with +1 meaning true."""
    words = [[x] * m + [y] * m + [min(x, y)] * m for x, y in product((-1, 1), repeat=2)]
    rows = []
    for group in range(3):
        start = m * group
        row = []
        for j in range(m):
            first = start + j
            # One seed compares to the next group. Disagreement can now occur
            # even on a clean word, depending on both the word and the target.
            second = start + (j + 1) % m if j else (start + m) % (3 * m)
            fallback = [(start + 2 * m) % (3 * m), -1, 1]
            row.append(
                [f"1/{m}", [first, [second, -1, fallback], [second, fallback, 1]]]
            )
        rows.extend([row] * m)
    return {"words": words, "rows": rows, "delta": "1/6"}


def multiplexer():
    """A first address selects between two other pairs. All five may be needed."""
    words = [
        [x, b, c, d, e, b * c if x == 1 else d * e]
        for x, b, c, d, e in product((-1, 1), repeat=5)
    ]
    tree = [0, parity([3, 4]), parity([1, 2])]
    return {
        "words": words,
        "rows": [[[1, [i, -1, 1]]] for i in range(5)] + [[[1, tree]]],
        "delta": "1/6",
    }


def residual_sequence(count):
    """Floating point for plotting. The exact recurrence is checked separately."""
    residual = 0.0
    for j in range(count + 1):
        yield j, 2 * 0.75**j - 1, 1 - residual
        residual = (0.25 + residual**3) / 0.75
