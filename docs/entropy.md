# Three queries and short expressions

[Working paper](../preprints/Three-query-linear-local-correction-over-finite-fields-December-17-2026/main.pdf) · [Proofs in Lean](../lean/README.md#three-query-correction-over-finite-fields) · [Independent checks](../benchmarks/entropy/README.md)

A generator matrix has one column for each position. The syndrome of a coefficient vector is the linear combination of those columns. Two vectors with the same syndrome differ by a word of the dual code. The fewest nonzero coefficients needed for a syndrome give its coset weight. The largest coset weight is the covering radius of the dual.

The [general theorem](../preprints/Three-query-linear-local-correction-over-finite-fields-December-17-2026/main.pdf#page=2) is an existence result. The calculator finds a shortest expression in two families whose syndromes can be written as symmetric matrices. It works directly with a matrix of dimension $d$, even when the code has exponentially many positions.

## Binary affine example

Run from the repository root with Python 3.10 or later.

```sh
python3 -m src.entropy.express affine 4 '[[0,1],[1,0]]' --parity 0
```

A point $x$ of $\mathbb F_Q^d$, with $Q=2^g$, contributes parity one and matrix $xx^\mathsf T$. A sum has diagonal entries equal to the squares of its coordinate sums. Give the matrix as a square JSON array, including this diagonal. Specify the requested parity separately.

The command returns four points in order, $(1,0),(0,1),(1,1),(0,0)$. Their position numbers are `[1, 4, 5, 0]`. Number the positions from zero, with coordinate $i$ contributing $x_i Q^i$ from $i=0$ onward. A nonzero alternating matrix of rank two needs three terms. The origin supplies the extra unit of parity.

Here is the first example that distinguishes the radius formula from a [published radius of four](https://www.mathnet.ru/eng/pdm481).

```sh
python3 -m src.entropy.express affine 4 '[[0,1,0,0],[1,0,0,0],[0,0,0,1],[0,0,1,0]]' --parity 0
python3 -m src.entropy.rank_walk -g 2 -d 4 --weights
python3 benchmarks/entropy/incidence.py
```

All three commands give radius six or exhibit a syndrome of weight six. The independent enumeration uses only lines and XOR operations. It gives the following histogram.

| Minimum weight | 0 | 1 | 2 | 3 | 4 | 5 | 6 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Cosets | 1 | 256 | 16,320 | 274,176 | 1,029,231 | 774,144 | 3,024 |

The six points $e_1,e_2,e_1+e_2,e_3,e_4,e_3+e_4$ have zero sum. They give a matrix of rank four. Adding any affine line preserves their parity, sum and matrix. If a representative has $\ell$ points, the rows of its point matrix are in the sum-zero hyperplane of dimension $\ell-1$, so $\ell\ge5$. Parity forces $\ell\ge6$.

## Projective example

```sh
python3 -m src.entropy.express projective 3 '[[0,1],[1,0]]'
```

Here a column is a projective point normalized to have first nonzero coordinate one. The solver gives the pairs $(2,(1,1))$ and $(1,(1,2))$. The sum of their weighted outer products is the required matrix over $\mathbb F_3$. Its rank shows that two points are necessary.

The [solver](../src/entropy/express.py) verifies the returned matrix. Field labels are integers in $[0,q)$ with polynomial coefficients in increasing order as base-$p$ digits for $q=p^g$. A binary extension can take an explicit polynomial mask, for example `--modulus 0b111` for $X^2+X+1$. The [field helper](../src/entropy/field.py) is for small examples. Factoring $q$ by trial division and finding a modulus by enumeration can be expensive in the bit length of $q$. The elimination bound in the paper assumes a supplied field with efficient arithmetic.

## How much information does one more point give?

```sh
python3 -m src.entropy.rank_walk -g 2 -d 3 --steps 4
```

At each step add a uniformly chosen point, with replacement. The parity equals the step number modulo two. The [walk](../src/entropy/rank_walk.py) keeps only the rank and alternating type of the sum matrix. At $Q=4,d=3$, the first three entropy values are 0, 6 and 9.9375 bits. After three steps every syndrome of the specified parity occurs, with different probabilities.

| Column | Meaning |
|---|---|
| `r` | Number of summands already drawn |
| `entropy_bits` | Shannon entropy of the sum in bits |
| `tau` | Mean chi-squared divergence for a fixed next label compared with the random next label |
| `missing_fraction` | Fraction of matrices still unreachable at that parity |

![Entropy gain and excess in the second-moment bound.](entropy.png)

At length $2^{48}$ the two point spaces have field dimensions 24 and 16. The curves show how much each next point adds to the entropy. The right panel measures the excess of $\log_2(1+\tau_r)$ over that increment. The [paper](../preprints/Three-query-linear-local-correction-over-finite-fields-December-17-2026/main.pdf#page=12) bounds the total excess by two bits for these lifts over every $Q\ge4$. For $Q=4$ and $1\le d\le64$ a [rational check](../benchmarks/entropy/replay.py) improves the total to less than $5/12$ bit.

The counts and divergences use integer or rational arithmetic. The displayed logarithms and the plotted curves use floating point. The figure can be regenerated with `make figures`.
