"""Exact finite arithmetic for the dimension argument.

The bound uses ordered pair sums and two moments of a uniformly random
codeword. Integers also certify all comparisons with the logarithmic target.
This does not enumerate codes or test the group classification.
"""

from math import gcd


def feasible(m, lam):
    """Necessary divisibilities for the pair multiplicity lam."""
    n = m - 1
    return (
        2 <= 2 * lam <= m - 2
        and m * n % (2 * lam + 2) == 0
        and n * lam % 3 == 0
        and m * n * lam % 12 == 0
    )


def moment_bound(m, lam, bound=None):
    """Return floor(1+log2(ratio)) with |m-2w| bounded by bound.

    The default uses the integer lower bound on both w and m-w.
    A pair (b, d) instead uses the rational b/d.
    """
    if bound is None:
        bound = (m - 2 * ((m + 4) // 3), 1)
    b, d = bound
    top = m * ((m * d) ** 2 - b**2)
    bottom = (m + (2 * lam + 2) * (m - 1)) * d**2 - b**2
    if not 0 < bottom <= top:
        raise ValueError("the fourth moment does not give a dimension bound here")
    return (top // bottom).bit_length()


def strict(m, k):
    """Certify k < 1+D/2+D^2/4 using a lower bound on D in tenths."""
    t = (m**10).bit_length() - 1
    return 400 * k < 400 + 20 * t + t**2


def small():
    for m in range(4, 29):
        for lam in range(1, m // 2):
            if feasible(m, lam):
                yield m, lam, moment_bound(m, lam)


def sieve():
    """Triples enlarged by the all-ones word, including the pair-sum size."""
    for m, lam, _ in small():
        scores = [
            m - 2 * w
            for w in range((m + 4) // 3, m // 2 + 1)
            if w * (m - w) % (lam + 1) == 0
        ]
        if not scores:
            continue
        sums = 1 + m * (m - 1) // (2 * lam + 2)
        for s in range((sums - 1).bit_length(), moment_bound(m, lam, (max(scores), 1))):
            yield m, lam, s, sums


def unitary():
    for q in (5, 7, 9, 11, 13, 17):
        m = q**3 + 1
        size = (q**2 - 1) // gcd(3, q + 1)
        lam = next(
            j * size // 2
            for j in range(1, (m - 2) // size + 1)
            if feasible(m, j * size // 2)
        )
        yield q, m, lam, moment_bound(m, lam, (m, 3))


if __name__ == "__main__":
    print("length, pair multiplicity, upper bound")
    for row in small():
        print(*row)
    print("length, pair multiplicity, extended dimension minus one, pair sums")
    for row in sieve():
        print(*row)
    print("q, length, minimum admissible multiplicity, upper bound")
    for row in unitary():
        print(*row)
