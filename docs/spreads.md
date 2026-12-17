# Reconstructing missing repair triples

[Paper](../preprints/Extremal-ranks-of-line-spreads-and-quadratic-local-correction-December-17-2026/main.pdf) · [Proof guide](../preprints/Extremal-ranks-of-line-spreads-and-quadratic-local-correction-December-17-2026/README.md) · [Finite checks](../benchmarks/spreads/README.md) · [Lean](../lean/README.md#extremal-ranks-of-line-spreads-and-quadratic-local-correction)

Consider 64 binary positions numbered 0 through 63. We know 18 disjoint triples of positions whose XOR recovers the bit at 0. Can we recover the three missing triples in the same span of quadratic checks?

```sh
python3 -m src.spreads.recover examples/repairs-18.json
```

The [input](../examples/repairs-18.json) has rank nine. The unique completion at that rank adds **(27, 38, 61), (28, 36, 56) and (30, 41, 55)**. If we allow the rank to grow, the theorem gives no uniqueness guarantee.

Try a [different set of 17 triples](../examples/repairs-17.json), also of rank nine.

```sh
python3 -m src.spreads.recover examples/repairs-17.json
```

Position 16 has no possible line in the span. This is the obstruction proving that the guarantee at 18 cannot be improved to 17.

## Using other inputs

The input object has two fields. `n` is an even binary vector dimension of at least four. `triples` lists pairwise disjoint triples of integers in $[1,2^n-1]$, each with bitwise XOR zero. For a different target, first XOR the target index into all the helper indices. With a linear code of quadratic functions containing all affine functions these are exactly the possible shapes of a three-position repair. Whether the code satisfies a particular repair is an additional condition.

```json
{"n": 4, "triples": [[1, 2, 3], [4, 8, 12], [5, 10, 15], [6, 11, 13]]}
```

For each triple $(x,y,x+y)$ form a row $x\wedge y$ whose entries are $x_i y_j+x_j y_i$ for $i<j$. Let $W$ be the row span. The [binary solver](../src/spreads/binary.py) performs Gaussian elimination for each nonzero $x$ to find

$$
K_x=\{y:x\wedge y\in W\}.
$$

Since $x\in K_x$, the number of compatible lines through $x$ is $2^{\dim K_x-1}-1$. The solver verifies that every point has exactly one such line and returns the missing ones. Zero choices exclude a completion of the same rank. Multiple choices are inconclusive. The scan visits up to $2^n-1$ points. For a single point one can call `Span(triples, n).incident(x)`.

The reported dimension is that of **all** quadratic functions satisfying the listed checks, including affine functions. A code using the checks may have smaller dimension.

## Exact thresholds over finite fields

```sh
python3 -m src.spreads.bounds 2 3
python3 -m src.spreads.bounds 2 4
python3 -m src.spreads.bounds 3 3
```

The arguments are the field order $q$ and an integer $d\ge 2$. The [calculator](../src/spreads/bounds.py) uses integers and rational arithmetic. Trial division to check prime powers is intended for ordinary field orders.

| $q$ | $d$ | Maximum at rank $\le d^2-1$ | Full size at $d^2$ | Maximum at rank $\le d^2+1$ | Sufficient for completion in dimension $2d$ |
|---|---|---|---|---|---|
| 2 | 2 | 3 | 5 | 6 | 5 |
| 2 | 3 | 15 | 21 | 22 | 18 |
| 2 | 4 | 53 | 85 | 86 | 70 |
| 3 | 3 | 37 | 91 | 92 | 65 |

The three maxima allow **any ambient dimension**. Completion assumes rank at most $d^2$. The sufficient count for completion is known to be sharp at $(q,d)=(2,3)$. For the 256-position quadratic code, 54 disjoint repair triples at one target already bound the dimension by 21 bits. At 70 triples equality identifies the code up to permutation.

![Counts forcing rank nine or unique completion and the two binary hyperplane distributions](spreads.png)
