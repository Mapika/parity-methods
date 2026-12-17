"""Compute the coset weight histogram using only binary incidences of AG(4,4).

The enumeration uses no moment map, matrix rank classification or formula for
the covering radius. An integer bit set represents a ball in the quotient.
"""


def gf4(x, y):
    # Literal table in the basis [1, X] with X^2=X+1.
    return ((0, 0, 0, 0), (0, 1, 2, 3), (0, 2, 3, 1), (0, 3, 1, 2))[x][y]


def quotient():
    # Indices have four base-four digits. Use each direction once.
    def scale(t, x):
        return sum(gf4(t, x >> i & 3) << i for i in range(0, 8, 2))

    def reduce_word(word):
        for i, mask in basis.items():
            if word >> i & 1:
                word ^= mask
        return word

    basis = {}
    lines = 0
    for v in range(1, 256):
        direction = [scale(t, v) for t in range(4)]
        if min(direction[1:]) != v:
            continue
        for x in range(256):
            points = [x ^ y for y in direction]
            if x != min(points):
                continue
            lines += 1
            row = reduce_word(sum(1 << y for y in points))
            if row:
                basis[row.bit_length() - 1] = row
    free = sorted(set(range(256)).difference(basis))
    columns = []
    for i in range(256):
        reduced = reduce_word(1 << i)
        columns.append(sum(((reduced >> k) & 1) << j for j, k in enumerate(free)))
    return lines, len(basis), columns


def histogram(bits, columns):
    """Breadth-first search by unions of XOR translates."""
    size = 1 << bits
    masks = []
    for j in range(bits):
        # The lower half of every block of 2**(j+1) consecutive bits.
        mask, span = (1 << (1 << j)) - 1, 1 << (j + 1)
        while span < size:
            mask |= mask << span
            span *= 2
        masks.append(mask)

    def advance(values, shifts, j):
        if not shifts:
            return 0
        if not j:
            return values
        # The two subtrees specify lower bits of all required translations.
        stride = 1 << (j - 1)
        low = advance(values, [x for x in shifts if x < stride], j - 1)
        high = advance(values, [x - stride for x in shifts if x >= stride], j - 1)
        mask = masks[j - 1]
        return low | ((high & mask) << stride) | ((high >> stride) & mask)

    ball = 1
    counts = [1]
    while ball.bit_count() < size:
        old = ball.bit_count()
        ball |= advance(ball, columns, bits)
        counts.append(ball.bit_count() - old)
        if not counts[-1]:
            raise ArithmeticError("columns do not generate the quotient")
    return counts


def main():
    lines, rank, columns = quotient()
    if (lines, rank) != (5440, 235):
        raise ArithmeticError((lines, rank))
    counts = histogram(256 - rank, columns)
    if counts != [1, 256, 16320, 274176, 1029231, 774144, 3024]:
        raise ArithmeticError(counts)
    print(f"{lines} lines, rank {rank}, {sum(counts)} cosets, histogram {counts}")


if __name__ == "__main__":
    main()
