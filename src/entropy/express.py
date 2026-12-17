"""Shortest column expressions from symmetric matrices.

Run as a module from the repository root.
    python -m src.entropy.express affine 4 '[[0,1],[1,0]]' --parity 0
    python -m src.entropy.express projective 3 '[[0,1],[1,0]]'
"""

import argparse
import json

from .field import FiniteField


def _copy(field, matrix):
    if not isinstance(matrix, (list, tuple)) or not matrix:
        raise ValueError("use a nonempty square matrix")
    if any(
        not isinstance(row, (list, tuple)) or len(row) != len(matrix) for row in matrix
    ):
        raise ValueError("use a square matrix")
    for i, row in enumerate(matrix):
        for j, a in enumerate(row):
            field.validate(a)
            if a != matrix[j][i]:
                raise ValueError("the matrix must be symmetric")
    return [list(row) for row in matrix]


def factor(field, matrix):
    """Minimum list of (c, x) with sum c x x^T equal to matrix.

    In characteristic two all coefficients are one. If the remaining
    matrix is alternating, eliminate a hyperbolic pair, then replace
    one earlier vector z by z+u, z+v and z+u+v. Start with z=0 when
    no previous vector exists.
    """
    M = _copy(field, matrix)
    indices = range(len(M))
    add, mul, neg, scale = field.add, field.mul, field.neg, field.scale

    def col(j):
        return tuple(M[i][j] for i in indices)

    def subtract(u, v):
        for i in indices:
            if u[i]:
                for j in indices:
                    M[i][j] = add(M[i][j], neg(mul(u[i], v[j])))

    terms = []
    while True:
        i = next((i for i in indices if M[i][i]), None)
        if i is not None:
            v, pivot = col(i), M[i][i]
        else:
            edge = next(((i, j) for i in indices for j in range(i) if M[i][j]), None)
            if edge is None:
                return terms
            i, j = edge
            a = M[i][j]
            if field.p == 2:
                u, v = col(i), scale(field.inv(a), col(j))
                subtract(u, v)
                subtract(v, u)
                z = terms.pop()[1] if terms else (0,) * len(M)
                for w in (u, v, field.plus(u, v)):
                    terms.append((1, field.plus(z, w)))
                continue
            v, pivot = field.plus(col(i), col(j)), add(a, a)

        c = field.inv(pivot)
        subtract(scale(c, v), v)
        if field.p == 2:
            terms.append((1, scale(field.power(c, field.q // 2), v)))
        else:
            terms.append((c, v))


def projective(field, matrix):
    """Normalize each projective point at its first nonzero coordinate."""
    if field.q < 3:
        raise ValueError("the three-query projective examples use q >= 3")
    result = []
    for c, v in factor(field, matrix):
        b = next(x for x in v if x)
        result.append((field.mul(c, field.mul(b, b)), field.scale(field.inv(b), v)))
    return result


def affine(field, matrix, parity):
    """Shortest list of affine points, without writing the ambient code."""
    if field.p != 2 or type(parity) is not int or parity not in (0, 1):
        raise ValueError("the binary lift needs characteristic two and parity 0 or 1")
    points = [v for _, v in factor(field, matrix)]
    if len(points) % 2 != parity:
        points.append((0,) * len(matrix))
    return points


def encode_symmetric(field, d, terms):
    """Reconstruct a syndrome from (coefficient, vector) pairs."""
    m = [[0] * d for _ in range(d)]
    for c, x in terms:
        if len(x) != d:
            raise ValueError("inconsistent point dimension")
        for i, u in enumerate(field.scale(c, x)):
            for j, v in enumerate(x):
                m[i][j] = field.add(m[i][j], field.mul(u, v))
    return m


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("family", choices=("affine", "projective"))
    parser.add_argument("q", type=int)
    parser.add_argument("matrix", type=json.loads, help="a symmetric matrix as JSON")
    parser.add_argument("--parity", type=int, choices=(0, 1))
    parser.add_argument(
        "--modulus", type=lambda x: int(x, 0), help="binary polynomial mask"
    )
    args = parser.parse_args()
    try:
        f = FiniteField(args.q, args.modulus)
        M = _copy(f, args.matrix)
        result = dict(family=args.family, q=f.q, modulus=f.modulus, dimension=len(M))
        if args.family == "affine":
            if args.parity is None:
                parser.error("supply --parity for the binary affine example")
            points = affine(f, M, args.parity)
            terms = [(1, v) for v in points]
            result["parity"] = args.parity
            result["first_moments"] = [
                f.power(row[i], f.q // 2) for i, row in enumerate(M)
            ]
            result["indices"] = [
                sum(x * f.q**i for i, x in enumerate(v)) for v in points
            ]
        else:
            if args.parity is not None:
                parser.error("--parity is only for the affine example")
            terms = projective(f, M)
        result["weight"] = len(terms)
        result["terms"] = [dict(coefficient=c, point=v) for c, v in terms]
        if encode_symmetric(f, len(M), terms) != M:
            raise ArithmeticError("matrix reconstruction failed")
        print(json.dumps(result, indent=2))
    except ValueError as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
